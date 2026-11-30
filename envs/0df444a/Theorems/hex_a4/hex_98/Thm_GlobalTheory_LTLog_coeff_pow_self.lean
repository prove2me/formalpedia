-- Prove2me | Theorems.hex_a4.hex_98.Thm_GlobalTheory_LTLog_coeff_pow_self
-- name    : GlobalTheory.LTLog.coeff_pow_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:24:56.107724+00:00
-- url     : https://prove2.me/theorems/a498747f-e898-59a8-b1b1-236b118943d5
-- title:
--   LTLog: coeff pow self
-- statement:
--   The LTLog construction uses the coeff pow self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L194-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L194-L199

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
variable [Finite (IsLocalRing.ResidueField A)]
omit [IsDomain A] [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]

theorem GlobalTheory.LTLog.coeff_pow_self {u : PowerSeries A} (hu : PowerSeries.constantCoeff u = 0) (m : ℕ) :
    PowerSeries.coeff m (u ^ m) = PowerSeries.coeff 1 u ^ m := by sorry
