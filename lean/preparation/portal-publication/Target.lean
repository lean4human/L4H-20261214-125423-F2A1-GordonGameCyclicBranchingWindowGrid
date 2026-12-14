import Mathlib

def gordonLegal {G : Type*} [DecidableEq G] (advance : G → G → G)
    (current : G) (visited used : Finset G) (step : G) : Prop :=
  step ∉ used ∧ advance current step ∉ visited

def gordonWins {G : Type*} [DecidableEq G] (advance : G → G → G) :
    ℕ → G → Finset G → Finset G → Prop
  | 0, _, _, _ => False
  | fuel + 1, current, visited, used =>
      ∃ step, gordonLegal advance current visited used step ∧
        ¬ gordonWins advance fuel (advance current step)
          (insert (advance current step) visited) (insert step used)

def gordonFirstWins {G : Type*} [Fintype G] [DecidableEq G]
    (advance : G → G → G) (identity : G) : Prop :=
  gordonWins advance (Fintype.card G) identity {identity} ∅

def gordonWinsBy {G : Type*} [DecidableEq G] (advance : G → G → G) :
    Bool → ℕ → G → Finset G → Finset G → Prop
  | winnerToMove, 0, current, visited, used =>
      winnerToMove = false ∧ ∀ step, ¬ gordonLegal advance current visited used step
  | true, fuel+1, current, visited, used =>
      ∃ step, gordonLegal advance current visited used step ∧
        gordonWinsBy advance false fuel (advance current step)
          (insert (advance current step) visited) (insert step used)
  | false, fuel+1, current, visited, used =>
      ∀ step, gordonLegal advance current visited used step →
        gordonWinsBy advance true fuel (advance current step)
          (insert (advance current step) visited) (insert step used)

def gordonCyclicRemoteness : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 18 →
    let isWhite := decide (n % 2 = 0)
    gordonWinsBy (G := ZMod n) (· + ·) isWhite (n-3) 0 {0} ∅ ∧
      ¬ gordonWinsBy (G := ZMod n) (· + ·) isWhite (n-4) 0 {0} ∅

def gordonFatAfter {G : Type*} [DecidableEq G] (advance : G → G → G)
    (finalDepth radius : ℕ) :
    Bool → ℕ → ℕ → G → Finset G → Finset G → Prop
  | winnerToMove, 0, _, current, visited, used =>
      winnerToMove = false ∧ ∀ step, ¬ gordonLegal advance current visited used step
  | true, fuel+1, depth, current, visited, used =>
      let allowed := fun step =>
        gordonLegal advance current visited used step ∧
        gordonFatAfter advance finalDepth radius false fuel (depth+1) (advance current step)
          (insert (advance current step) visited) (insert step used)
      (∃ step, allowed step) ∧
        ((1 < depth ∧ depth + radius < finalDepth) →
          ∃ a b, a ≠ b ∧ allowed a ∧ allowed b)
  | false, fuel+1, depth, current, visited, used =>
      ∀ step, gordonLegal advance current visited used step →
        gordonFatAfter advance finalDepth radius true fuel (depth+1) (advance current step)
          (insert (advance current step) visited) (insert step used)

def gordonFatGrid : Prop :=
  ∀ n ∈ ([10,11,12,13,14,15,16,17,18] : List ℕ), ∀ r ∈ ([4,6,8,10] : List ℕ),
    gordonFatAfter (G := ZMod n) (· + ·) (n-1) r (decide (n%2=0)) n 0 0 {0} ∅ ↔
      (r = 6 ∧ n = 11) ∨ (r = 8 ∧ n ≤ 13) ∨ (r = 10 ∧ n ≤ 14)

def gordonNormalizedBlackWinningReplies (p : ℕ) : Set (ZMod p) :=
  {d | gordonLegal (· + ·) 1 {0,1} {1} d ∧
    ¬ gordonWins (· + ·) (p-2) (1+d) {0,1,1+d} {1,d}}

def gordonPublishedReplyCounts : Prop :=
  (gordonNormalizedBlackWinningReplies 7).ncard = 2 ∧
  (gordonNormalizedBlackWinningReplies 11).ncard = 7 ∧
  (gordonNormalizedBlackWinningReplies 13).ncard = 7 ∧
  (gordonNormalizedBlackWinningReplies 17).ncard = 12 ∧
  (gordonNormalizedBlackWinningReplies 19).ncard = 16

def wishpool_target_prop : Prop :=
  gordonFatGrid
