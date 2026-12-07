-- Prove2me | Theorems.hex_56.hex_fd.Thm_PvsNP_DyadicCheckpointSplice_guarded_left_half_determines_exposed_bit
-- name    : PvsNP.DyadicCheckpointSplice.guarded_left_half_determines_exposed_bit
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T11:11:42.558197+00:00
-- url     : https://prove2.me/theorems/56fd8f08-57f6-525d-b2fc-7d7ef3e2a16d
-- title:
--   One guarded half interval determines an exposed checkpoint bit
-- statement:
--   Consider a deterministic half-block transition in an aligned binary tree of blocks. A boundary or midpoint guard states which configurations are eligible at that time. Every genuine half step from an eligible state satisfies the corresponding half-block relation and reaches an eligible state. The two child relations imply a parent relation when their three interface states meet their guards. The true seed is eligible, and an admitted root pair with eligible endpoint satisfies a designated terminal property. In a selected block, the correct bit identifies the actual midpoint and resuming from the flipped candidate violates the terminal property. Prove that the left half relation from the true start of the block, together with the midpoint guard, accepts precisely the genuine bit.
-- source:
--   A guarded form and single-interval strengthening of the dyadic prefix determination theorem on Prove2Me, with Floyd-style assertions carried across composition.

import Mathlib

set_option autoImplicit false

theorem PvsNP.DyadicCheckpointSplice.guarded_left_half_determines_exposed_bit {S : Type} (half : S → S)
    (boundaryGuard midpointGuard : ℕ → S → Prop)
    (left right : ℕ → S → S → Prop) (block : ℕ → ℕ → S → S → Prop)
    (stepLeft : ∀ i x, boundaryGuard i x → left i x (half x) ∧ midpointGuard i (half x))
    (stepRight : ∀ i x, midpointGuard i x → right i x (half x) ∧ boundaryGuard (i+1) (half x))
    (joinHalf : ∀ i x y z, boundaryGuard i x → midpointGuard i y → boundaryGuard (i+1) z →
      left i x y → right i y z → block 0 i x z)
    (joinBlock : ∀ d i x y z, boundaryGuard i x → boundaryGuard (i+2^d) y →
      boundaryGuard ((i+2^d)+2^d) z →
      block d i x y → block d (i+2^d) y z → block (d+1) i x z)
    (seed : S) (initial : boundaryGuard 0 seed) (depth query : ℕ) (before : query < 2^depth)
    (candidate : Bool → S) (answer : Bool)
    (genuine : candidate answer = half (((fun x => half (half x))^[query]) seed))
    (good : S → Prop)
    (sound : ∀ z, block depth 0 seed z → boundaryGuard (2^depth) z → good z)
    (wrong : ¬good (((fun x => half (half x))^[2^depth-(query+1)]) (half (candidate (!answer)))))
    (bit : Bool) :
    (left query (((fun x => half (half x))^[query]) seed) (candidate bit) ∧
      midpointGuard query (candidate bit)) ↔ bit = answer := by
  sorry
