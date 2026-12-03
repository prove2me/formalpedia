-- Prove2me | Theorems.hex_6f.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_exists_le_span_f2b659e92856
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_exists_le_span_f2b659e92856
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:46:23.975634+00:00
-- url     : https://prove2.me/theorems/6f5b5c45-d032-506a-950d-de6bb568f7de
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero exists le span f2b659e92856: P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero exists le span f2b659e92856
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero exists le span f2b659e92856 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero exists le span f2b659e92856 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsDimZero.lean#L158-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsDimZero.lean#L158-L185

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_exists_le_span_f2b659e92856 {y : (Σ k, ι k) → Ω} (hP : IsArithVar (mCoordIdeal y) 1) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) : ∃ D : ℕ, Subalgebra.toSubmodule (chartRingQ y c) ≤
      Submodule.span ℚ {x | ∃ m, (∀ k, _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m k ≤ D) ∧ monVal (rt y c) m = x} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionsDimZero».«exists_le_span» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_exists_le_span_f2b659e92856
