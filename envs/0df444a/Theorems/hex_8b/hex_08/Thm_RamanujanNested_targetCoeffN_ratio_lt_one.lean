-- Prove2me | Theorems.hex_8b.hex_08.Thm_RamanujanNested_targetCoeffN_ratio_lt_one
-- name    : RamanujanNested.targetCoeffN_ratio_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:57:03.899092+00:00
-- url     : https://prove2.me/theorems/8b08496e-7d75-4630-afec-3400ab487906
-- title:
--   Ramanujan Nested: target Coeff N ratio lt one
-- statement:
--   The contraction ratio is strictly below `1`, unconditionally for `t > 0`:
--   `t^n - 1 < t^n` always, so `\rho_n = (t^n-1)/t^n < 1`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L177-L188
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L177-L188

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetCoeffN_ratio_lt_one {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1 ≤ t) :
    targetCoeffN n t / t ^ (n - 1) < 1 := by sorry
