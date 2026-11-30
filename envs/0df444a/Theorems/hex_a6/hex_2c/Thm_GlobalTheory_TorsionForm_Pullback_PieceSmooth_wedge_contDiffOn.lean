-- Prove2me | Theorems.hex_a6.hex_2c.Thm_GlobalTheory_TorsionForm_Pullback_PieceSmooth_wedge_contDiffOn
-- name    : GlobalTheory.TorsionForm.Pullback.PieceSmooth.wedge_contDiffOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:04.988548+00:00
-- url     : https://prove2.me/theorems/a62cb437-72e5-4915-b087-6a0751c55d0d
-- title:
--   Piece Smooth: wedge cont Diff On
-- statement:
--   The Piece Smooth construction uses the wedge cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaPieceSmooth.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaPieceSmooth.lean#L18-L25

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

theorem GlobalTheory.TorsionForm.Pullback.PieceSmooth.wedge_contDiffOn {m : ℕ} (i : Fin m) {U : Set (Pt E g)} {F : Pt E g → Ext m}
    (hF : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ ∞ (fun Q => wedge i (F Q)) U := by sorry
