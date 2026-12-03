-- Prove2me | Theorems.hex_92.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_valueSpan_eq_96d5d56cbbd4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_valueSpan_eq_96d5d56cbbd4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:46:29.782458+00:00
-- url     : https://prove2.me/theorems/92c8fd50-dfd2-5a8e-99cb-091179e27396
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero value Span eq 96d5d56cbbd4: P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero value Span eq 96d5d56cbbd4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero value Span eq 96d5d56cbbd4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero value Span eq 96d5d56cbbd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsDimZero.lean#L187-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsDimZero.lean#L187-L197

import Mathlib
import Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_valueSpan_eq_96d5d56cbbd4 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (D : ℕ)
    (hD : Subalgebra.toSubmodule (chartRingQ y c) ≤
      Submodule.span ℚ {x | ∃ m, (∀ k, _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m k ≤ D) ∧ monVal (rt y c) m = x})
    (d : K → ℕ) (hd : ∀ k, D ≤ d k) :
    valueSpan y d = (Subalgebra.toSubmodule (chartRingQ y c)).map
      (LinearMap.mulRight ℚ (∏ k, y ⟨k, c k⟩ ^ d k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionsDimZero».«valueSpan_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_valueSpan_eq_96d5d56cbbd4
