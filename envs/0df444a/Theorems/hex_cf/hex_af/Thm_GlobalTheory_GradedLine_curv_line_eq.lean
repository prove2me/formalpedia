-- Prove2me | Theorems.hex_cf.hex_af.Thm_GlobalTheory_GradedLine_curv_line_eq
-- name    : GlobalTheory.GradedLine.curv_line_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:01:17.434023+00:00
-- url     : https://prove2.me/theorems/cfafee64-0bb7-5cad-a6c6-05a677279fd4
-- title:
--   Graded Line: curv line eq
-- statement:
--   The Graded Line construction uses the curv line eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L380-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L380-L415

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

theorem GlobalTheory.GradedLine.curv_line_eq (hH : IsPosFrame U H) (hF : IsFlagFamily Y U π A)
    (he : IsUnitaryFlagFrame Y H π A e) {y : E} (hy : y ∈ Y) (i : Fin n) (ξ η : E) :
    curv (lineGram H π A i) y ξ η () () =
      -mdbar (fun x => cholC (fun x => (e x)⁻¹) x ξ) y η i i
        - mdel (fun x => cholB (fun x => (e x)⁻¹) x η) y ξ i i := by sorry
