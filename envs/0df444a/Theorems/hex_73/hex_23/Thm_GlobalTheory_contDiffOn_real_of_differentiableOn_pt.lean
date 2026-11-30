-- Prove2me | Theorems.hex_73.hex_23.Thm_GlobalTheory_contDiffOn_real_of_differentiableOn_pt
-- name    : GlobalTheory.contDiffOn_real_of_differentiableOn_pt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:32.253489+00:00
-- url     : https://prove2.me/theorems/7323a755-8147-5097-9389-f1eed28aaaee
-- title:
--   Global Theory: cont Diff On real of differentiable On pt
-- statement:
--   The Global Theory construction uses the cont Diff On real of differentiable On pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicSmoothOnOpen.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicSmoothOnOpen.lean#L9-L23

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_ec.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory

theorem GlobalTheory.contDiffOn_real_of_differentiableOn_pt {g : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {s : Set (Pt E g)} {φ : Pt E g → ℂ}
    (hs : IsOpen s) (hφ : DifferentiableOn ℂ φ s) : ContDiffOn ℝ ∞ φ s := by sorry
