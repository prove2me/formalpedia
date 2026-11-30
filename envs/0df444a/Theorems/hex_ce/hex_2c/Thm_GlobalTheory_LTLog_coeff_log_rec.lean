-- Prove2me | Theorems.hex_ce.hex_2c.Thm_GlobalTheory_LTLog_coeff_log_rec
-- name    : GlobalTheory.LTLog.coeff_log_rec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:24:51.203587+00:00
-- url     : https://prove2.me/theorems/ce2cf41c-8236-5ff4-ad73-7a3c9320debb
-- title:
--   LTLog: coeff log rec
-- statement:
--   The LTLog construction uses the coeff log rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L203-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L203-L220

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
omit [Finite (IsLocalRing.ResidueField A)]

theorem GlobalTheory.LTLog.coeff_log_rec (k : ℕ) :
    (algebraMap A K π - algebraMap A K π ^ k) * PowerSeries.coeff k (log K hπ hf) =
      ∑ m ∈ Finset.range k, PowerSeries.coeff m (log K hπ hf) *
        algebraMap A K (PowerSeries.coeff k (f ^ m)) := by sorry
