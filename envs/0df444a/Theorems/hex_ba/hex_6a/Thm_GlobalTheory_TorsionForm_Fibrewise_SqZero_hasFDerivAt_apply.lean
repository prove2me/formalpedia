-- Prove2me | Theorems.hex_ba.hex_6a.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_hasFDerivAt_apply
-- name    : GlobalTheory.TorsionForm.Fibrewise.SqZero.hasFDerivAt_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:04:33.878977+00:00
-- url     : https://prove2.me/theorems/ba6a95f4-5886-4495-b67e-9f414769d188
-- title:
--   Sq Zero: has FDeriv At apply
-- statement:
--   The Sq Zero construction uses the has FDeriv At apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDifferentialDualBasisCancel.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDifferentialDualBasisCancel.lean#L20-L23

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Definitions.hex_a8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise GlobalTheory.TorsionForm.Fibrewise.SqZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Fibrewise.SqZero.hasFDerivAt_apply (ψ : E → ℂ) (b : E) (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) b) (x : E) :
    HasFDerivAt (fun b' => fderiv ℝ ψ b' x)
      ((ContinuousLinearMap.apply ℝ ℂ x).comp (fderiv ℝ (fderiv ℝ ψ) b)) b := by sorry
