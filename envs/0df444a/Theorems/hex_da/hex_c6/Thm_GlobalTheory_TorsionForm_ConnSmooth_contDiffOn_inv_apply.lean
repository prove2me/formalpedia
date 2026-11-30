-- Prove2me | Theorems.hex_da.hex_c6.Thm_GlobalTheory_TorsionForm_ConnSmooth_contDiffOn_inv_apply
-- name    : GlobalTheory.TorsionForm.ConnSmooth.contDiffOn_inv_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:34:01.885185+00:00
-- url     : https://prove2.me/theorems/dac6c826-b826-4982-8833-4dbcc5408aa7
-- title:
--   Conn Smooth: cont Diff On inv apply
-- statement:
--   The Conn Smooth construction uses the cont Diff On inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionFormSmooth.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionFormSmooth.lean#L21-L32

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.ConnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.ConnSmooth.contDiffOn_inv_apply {B : Set E} {A : E → Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun b => A b i j) B) (hd : ∀ b ∈ B, (A b).det ≠ 0) (i j : Fin g) :
    ContDiffOn ℝ ∞ (fun b => (A b)⁻¹ i j) B := by sorry
