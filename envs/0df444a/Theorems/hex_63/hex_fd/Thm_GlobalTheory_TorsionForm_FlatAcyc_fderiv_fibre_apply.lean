-- Prove2me | Theorems.hex_63.hex_fd.Thm_GlobalTheory_TorsionForm_FlatAcyc_fderiv_fibre_apply
-- name    : GlobalTheory.TorsionForm.FlatAcyc.fderiv_fibre_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:35:24.218138+00:00
-- url     : https://prove2.me/theorems/63fda539-a0d5-4982-bc16-d06ce8b7cf10
-- title:
--   Flat Acyc: fderiv fibre apply
-- statement:
--   The Flat Acyc construction uses the fderiv fibre apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointFibreOperator.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointFibreOperator.lean#L32-L38

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [SMul ℂ W]

theorem GlobalTheory.TorsionForm.FlatAcyc.fderiv_fibre_apply {φ : Pt E g → W} {b : E} {z : Fin g → ℂ}
    (hφ : DifferentiableAt ℝ φ (b, z)) (v : Fin g → ℂ) :
    fderiv ℝ (fun z' => φ (b, z')) z v = fderiv ℝ φ (b, z) ((0 : E), v) := by sorry
