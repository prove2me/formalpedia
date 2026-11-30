-- Prove2me | Theorems.hex_4f.hex_2a.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_fderiv_d10
-- name    : GlobalTheory.TorsionForm.Fibrewise.SqZero.fderiv_d10
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:10:27.527119+00:00
-- url     : https://prove2.me/theorems/4f2a16d2-b7cc-51e6-8136-e7d2c082b8c9
-- title:
--   Sq Zero: fderiv d10
-- statement:
--   The Sq Zero construction uses the fderiv d10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDifferentialDualBasisCancel.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDifferentialDualBasisCancel.lean#L25-L35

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

theorem GlobalTheory.TorsionForm.Fibrewise.SqZero.fderiv_d10 (ψ : E → ℂ) (b : E) (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) b) (x y : E) :
    fderiv ℝ (fun b' => d10 ψ b' x) b y = (1/2 : ℂ) * (fderiv ℝ (fderiv ℝ ψ) b y x -
      Complex.I * fderiv ℝ (fderiv ℝ ψ) b y (Complex.I • x)) := by sorry
