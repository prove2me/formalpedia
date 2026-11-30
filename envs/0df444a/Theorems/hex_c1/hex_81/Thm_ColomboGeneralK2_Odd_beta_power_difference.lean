-- Prove2me | Theorems.hex_c1.hex_81.Thm_ColomboGeneralK2_Odd_beta_power_difference
-- name    : ColomboGeneralK2.Odd.beta_power_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:49.048632+00:00
-- url     : https://prove2.me/theorems/c1818ecb-8767-59e8-aa52-ab4c40efd20e
-- title:
--   Odd: beta power difference
-- statement:
--   The scalar Beta reduction for the odd power-difference kernel.
--
--   The first truncated-power product contributes on `x i < x j`, the second on
--   `x j < x i`; their relative minus sign is exactly what turns the latter case
--   into the odd power `(x j - x i)^(2*r+1)`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBetaIntegral.lean#L143-L180
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBetaIntegral.lean#L143-L180

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Definitions.hex_5d.hex_89.Def_ColomboGeneralK2_OddBetaIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.Odd.beta_power_difference {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (i j : Fin (2 * m)) :
    powerDifference x (2 * r + 1) i j =
      betaConstant r * ∫ t, betaSkewKernel r x t i j := by sorry
