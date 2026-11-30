-- Prove2me | Theorems.hex_9e.hex_91.Thm_PositivityTheory_HtPt_Gd_map_mem_span
-- name    : PositivityTheory.HtPt.Gd.map_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:48:20.181482+00:00
-- url     : https://prove2.me/theorems/9e910e6a-2cc5-5632-b841-551e62fd0f69
-- title:
--   Gd: map mem span
-- statement:
--   The Gd construction uses the map mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GdChart.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GdChart.lean#L15-L24

import Definitions.hex_c4.hex_03.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdDual
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_1f.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {C O : Type} [Field C] [CommRing O]
  [Algebra O C] {E : Type} [Field E] [NumberField E]

theorem PositivityTheory.HtPt.Gd.map_mem_span (φ : A →+* O) (ψ : K →+* C)
    (h : ∀ a, ψ (algebraMap A K a) = algebraMap O C (φ a)) {S : Set K} {S' : Set C}
    (hS : ∀ x ∈ S, ψ x ∈ S') {x : K} (hx : x ∈ Submodule.span A S) : ψ x ∈ Submodule.span O S' := by sorry
