-- Prove2me | Theorems.hex_8c.hex_b3.Thm_RamanujanNested_rollUpN_geomBounded
-- name    : RamanujanNested.rollUpN_geomBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:30.232622+00:00
-- url     : https://prove2.me/theorems/8cb32904-37e5-5bff-a140-9bc6d9136397
-- title:
--   Ramanujan Nested: roll Up N geom Bounded
-- statement:
--   **Geometric moving-ceiling boundedness, any root order.** Same hypotheses
--   as `rollUp_geomBounded`, generalized to `rollUpN`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChainNthRoot.lean#L29-L104
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChainNthRoot.lean#L29-L104

module
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_a5.hex_61.Def_RamanujanNested_PrimeChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUpN_geomBounded (n : ℕ) (hn : 2 ≤ n) {r A : ℝ} (hr : 1 < r) (hA : 0 ≤ A)
    (hAr : 1 ≤ A * (A - r ^ 2)) :
    ∀ (d i : ℕ) (b : ℕ → ℝ) (T : ℝ),
      (∀ k, 0 ≤ b k) → (∀ k, b k ≤ r ^ (i + k)) → 0 ≤ T → T ≤ A * r ^ i →
      0 ≤ rollUpN n b T d ∧ rollUpN n b T d ≤ A * r ^ i := by sorry
