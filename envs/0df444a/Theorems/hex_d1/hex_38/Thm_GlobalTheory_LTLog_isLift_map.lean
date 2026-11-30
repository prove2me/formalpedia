-- Prove2me | Theorems.hex_d1.hex_38.Thm_GlobalTheory_LTLog_isLift_map
-- name    : GlobalTheory.LTLog.isLift_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:24:21.25965+00:00
-- url     : https://prove2.me/theorems/d138d538-4b37-550b-9909-aca353f4212b
-- title:
--   LTLog: is Lift map
-- statement:
--   The LTLog construction uses the is Lift map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L77-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L77-L97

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

theorem GlobalTheory.LTLog.isLift_map {σ : Type*} [Finite σ] {u v : PowerSeries A}
    (hv : PowerSeries.constantCoeff v = 0) {ℓ φ : MvPowerSeries σ A}
    (h : IsLubinTateLift u v ℓ φ) :
    IsLubinTateLift (PowerSeries.map (algebraMap A K) u) (PowerSeries.map (algebraMap A K) v)
      (map (algebraMap A K) ℓ) (map (algebraMap A K) φ) := by sorry
