-- Prove2me | Theorems.hex_4c.hex_3f.Thm_GlobalTheory_GradedLine_cholB_diag
-- name    : GlobalTheory.GradedLine.cholB_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:00:16.829136+00:00
-- url     : https://prove2.me/theorems/4c3f57bd-77f3-56a3-b6c4-7b263242a6b0
-- title:
--   Graded Line: chol B diag
-- statement:
--   The Graded Line construction uses the chol B diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L295-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L295-L310

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GradedLine
open GlobalTheory.CholFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ} {U : Set (ι → ℂ)}
  {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E} {π : E → ι → ℂ}
  {A e : E → Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.GradedLine.cholB_diag (hH : IsPosFrame U H) (hF : IsFlagFamily Y U π A)
    (he : IsUnitaryFlagFrame Y H π A e) {x : E} (hx : x ∈ Y) (η : E) (i : Fin n) :
    cholB (fun x => (e x)⁻¹) x η i i =
      dbar (fun x => ((e x)⁻¹ * A x) i i) x η * (((e x)⁻¹ * A x) i i)⁻¹ := by sorry
