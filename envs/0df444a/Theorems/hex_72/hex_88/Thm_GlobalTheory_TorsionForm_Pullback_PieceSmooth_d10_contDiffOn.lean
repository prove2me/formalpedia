-- Prove2me | Theorems.hex_72.hex_88.Thm_GlobalTheory_TorsionForm_Pullback_PieceSmooth_d10_contDiffOn
-- name    : GlobalTheory.TorsionForm.Pullback.PieceSmooth.d10_contDiffOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:55.654675+00:00
-- url     : https://prove2.me/theorems/72888be4-2490-4628-b7e1-ce40f5ff8a7f
-- title:
--   Piece Smooth: d10 cont Diff On
-- statement:
--   The Piece Smooth construction uses the d10 cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaPieceSmooth.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaPieceSmooth.lean#L27-L33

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

theorem GlobalTheory.TorsionForm.Pullback.PieceSmooth.d10_contDiffOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Set (Pt E g)} (hU : IsOpen U) {f : Pt E g → W} (hf : ContDiffOn ℝ ∞ f U)
    {w : Pt E g → Pt E g} (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (fun Q => d10 f Q (w Q)) U := by sorry
