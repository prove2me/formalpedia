-- Prove2me | Theorems.hex_88.hex_4f.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_d_zero_one_eq_dEps_I
-- name    : GlobalTheory.TorsionForm.Fibrewise.SqZero.d_zero_one_eq_dEps_I
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:03:38.944692+00:00
-- url     : https://prove2.me/theorems/884f0adb-bee6-4d16-86f0-0ee66ccfc440
-- title:
--   Sq Zero: d zero one eq d Eps I
-- statement:
--   The Sq Zero construction uses the d zero one eq d Eps I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDifferentialDualBasisCancel.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDifferentialDualBasisCancel.lean#L17-L18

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

theorem GlobalTheory.TorsionForm.Fibrewise.SqZero.d_zero_one_eq_dEps_I (f : E → ℂ) (b y : E) :
    d01 f b y = (1/2 : ℂ) * (fderiv ℝ f b y + Complex.I * fderiv ℝ f b (Complex.I • y)) := by sorry
