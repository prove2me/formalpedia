-- Prove2me | Theorems.hex_d3.hex_87.Thm_RamanujanNested_rollUpNS_altCoeffR_step_mono
-- name    : RamanujanNested.rollUpNS_altCoeffR_step_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:57:00.700837+00:00
-- url     : https://prove2.me/theorems/d38773ef-af23-4a86-b4aa-aa2d697ddffb
-- title:
--   Ramanujan Nested: roll Up NS alt Coeff R step mono
-- statement:
--   **Depth-monotonicity, signed family.** Quantifying `N` inside the
--   induction (same shift trick as boundedness), using `altSum_shift_ge_one` for
--   the base case (this is the step that has no analogue in `NthRootChain.lean`,
--   since that file's `+1` convention makes the base case trivial regardless of
--   the coefficients' size).
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L253-L298
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L253-L298

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset

theorem RamanujanNested.rollUpNS_altCoeffR_step_mono {n : ℕ} (hn : 2 ≤ n) :
    ∀ (d : ℕ) (N : ℝ), 2 ≤ N →
      rollUpNS n (altCoeffR n N) 1 d ≤ rollUpNS n (altCoeffR n N) 1 (d + 1) := by sorry
