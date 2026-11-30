-- Prove2me | Theorems.hex_9d.hex_e4.Thm_P2M_GlobalTheory_ThetaMetSmooth_contDiffOn_inv_entry__a12694f99396
-- name    : P2M_GlobalTheory_ThetaMetSmooth_contDiffOn_inv_entry__a12694f99396
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:51.787253+00:00
-- url     : https://prove2.me/theorems/9de4e7a7-863f-500a-97a4-d97fa315fd7b
-- title:
--   P2 M Global Theory Theta Met Smooth cont Diff On inv entry  a12694f99396: P2 M Global Theory Theta Met Smooth cont Diff On inv entry  a12694f99396
-- statement:
--   The P2 M Global Theory Theta Met Smooth cont Diff On inv entry  a12694f99396 construction uses the P2 M Global Theory Theta Met Smooth cont Diff On inv entry  a12694f99396 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodQuadraticFormsSmooth.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodQuadraticFormsSmooth.lean#L16-L28

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetSmooth

theorem P2M_GlobalTheory_ThetaMetSmooth_contDiffOn_inv_entry__a12694f99396 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type} [Fintype ι]
    [DecidableEq ι] {M : X → Matrix ι ι ℝ} {s : Set X} (h : ∀ a b, ContDiffOn ℝ ∞ (fun x => M x a b) s)
    (hdet : ∀ x ∈ s, (M x).det ≠ 0) (k a : ι) :
    ContDiffOn ℝ ∞ (fun x => (M x)⁻¹ k a) s := by sorry

alias «GlobalTheory».«ThetaMetSmooth».«contDiffOn_inv_entry'» := P2M_GlobalTheory_ThetaMetSmooth_contDiffOn_inv_entry__a12694f99396
