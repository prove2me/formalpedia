-- Prove2me | Theorems.hex_62.hex_ef.Thm_GlobalTheory_GLq_HCFrobWeight_thetaInv_det_inv
-- name    : GlobalTheory.GLq.HCFrobWeight.thetaInv_det_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:38:56.62535+00:00
-- url     : https://prove2.me/theorems/62ef5aa4-de79-527b-b84f-005d8bf2e6ca
-- title:
--   HCFrob Weight: theta Inv det inv
-- statement:
--   The HCFrob Weight construction uses the theta Inv det inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIrrHarishChandraInductionThetaInvDet.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIrrHarishChandraInductionThetaInvDet.lean#L86-L88

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocity
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEq
import Definitions.hex_18.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrrHarishChandraInductionThetaInvDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HCFrobWeight
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.HCFrobWeight.thetaInv_det_inv (θ : (ZMod g)ˣ →* ℂˣ) (y : Gn g 1) :
    ((θ⁻¹ (Matrix.GeneralLinearGroup.det y⁻¹) : ℂˣ) : ℂ) = ((θ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ) := by sorry
