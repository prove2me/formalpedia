-- Prove2me | Theorems.hex_60.hex_d3.Thm_GlobalTheory_CholFrame_conn_chol
-- name    : GlobalTheory.CholFrame.conn_chol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:18.899409+00:00
-- url     : https://prove2.me/theorems/60d319ee-0e4d-5c3d-b562-686c280f0c05
-- title:
--   Chol Frame: conn chol
-- statement:
--   The Chol Frame construction uses the conn chol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L22-L36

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
open GlobalTheory GlobalTheory.CholFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {n : Type*} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CholFrame.conn_chol {P : E → Matrix n n ℂ} {y : E} (h : MContDiffAt 1 P y)
    (hu : IsUnit (P y).det) (ξ : E) :
    conn (fun x => (P x)ᵀ * (P x)ᴴᵀ) y ξ =
      (P y)⁻¹ * (cholC P y ξ + mdel P y ξ * (P y)⁻¹) * P y := by sorry
