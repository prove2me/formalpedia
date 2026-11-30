-- Prove2me | Theorems.hex_c6.hex_34.Thm_GlobalTheory_TorsionForm_Pullback_PieceSmooth_d01_contDiffOn
-- name    : GlobalTheory.TorsionForm.Pullback.PieceSmooth.d01_contDiffOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:35:37.967128+00:00
-- url     : https://prove2.me/theorems/c6347029-b5f5-410e-b82c-2c9b0ad8fced
-- title:
--   Piece Smooth: d01 cont Diff On
-- statement:
--   The Piece Smooth construction uses the d01 cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaPieceSmooth.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaPieceSmooth.lean#L35-L41

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftSmoothStatement
import Definitions.hex_05.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmoothStatement
import Definitions.hex_bc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.PieceSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.Pullback.PieceSmooth.d01_contDiffOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Set (Pt E g)} (hU : IsOpen U) {f : Pt E g → W} (hf : ContDiffOn ℝ ∞ f U)
    {w : Pt E g → Pt E g} (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (fun Q => d01 f Q (w Q)) U := by sorry
