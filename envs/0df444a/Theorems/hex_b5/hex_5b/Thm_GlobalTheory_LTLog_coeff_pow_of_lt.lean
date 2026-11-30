-- Prove2me | Theorems.hex_b5.hex_5b.Thm_GlobalTheory_LTLog_coeff_pow_of_lt
-- name    : GlobalTheory.LTLog.coeff_pow_of_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:24:51.319474+00:00
-- url     : https://prove2.me/theorems/b55b127b-cb62-5db4-8cac-3c4a5284b0e8
-- title:
--   LTLog: coeff pow of lt
-- statement:
--   The LTLog construction uses the coeff pow of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L188-L191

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

theorem GlobalTheory.LTLog.coeff_pow_of_lt {u : PowerSeries A} (hu : PowerSeries.constantCoeff u = 0) {m k : ℕ}
    (h : k < m) : PowerSeries.coeff k (u ^ m) = 0 := by sorry
