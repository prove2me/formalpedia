-- Prove2me | Theorems.hex_d0.hex_07.Thm_GlobalTheory_LTLog_isLift_log
-- name    : GlobalTheory.LTLog.isLift_log
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:24:22.820298+00:00
-- url     : https://prove2.me/theorems/d00796d0-1e41-5947-b29c-9e1a4304ccf9
-- title:
--   LTLog: is Lift log
-- statement:
--   The LTLog construction uses the is Lift log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L57-L59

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

theorem GlobalTheory.LTLog.isLift_log : IsLubinTateLift (PowerSeries.C (algebraMap A K π) * PowerSeries.X)
    (PowerSeries.map (algebraMap A K) f) (PowerSeries.X : PowerSeries K) (log K hπ hf) := by sorry
