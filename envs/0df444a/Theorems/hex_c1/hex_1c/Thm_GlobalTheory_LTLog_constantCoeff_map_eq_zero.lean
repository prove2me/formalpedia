-- Prove2me | Theorems.hex_c1.hex_1c.Thm_GlobalTheory_LTLog_constantCoeff_map_eq_zero
-- name    : GlobalTheory.LTLog.constantCoeff_map_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:25:10.075552+00:00
-- url     : https://prove2.me/theorems/c11c17af-51ab-57b7-9baf-d7cb94aaa357
-- title:
--   LTLog: constant Coeff map eq zero
-- statement:
--   The LTLog construction uses the constant Coeff map eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L70-L73

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
omit [IsDomain A] [IsDiscreteValuationRing A] [FaithfulSMul A K]

theorem GlobalTheory.LTLog.constantCoeff_map_eq_zero {u : PowerSeries A} (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.constantCoeff (PowerSeries.map (algebraMap A K) u) = 0 := by sorry
