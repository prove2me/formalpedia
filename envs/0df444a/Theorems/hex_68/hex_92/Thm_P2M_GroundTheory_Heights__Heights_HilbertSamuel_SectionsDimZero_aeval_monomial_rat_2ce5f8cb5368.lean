-- Prove2me | Theorems.hex_68.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_aeval_monomial_rat_2ce5f8cb5368
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_aeval_monomial_rat_2ce5f8cb5368
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:29.309842+00:00
-- url     : https://prove2.me/theorems/68927465-44b6-5f7b-91ca-13e95de123fc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero aeval monomial rat 2ce5f8cb5368: P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero aeval monomial rat 2ce5f8cb53
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero aeval monomial rat 2ce5f8cb5368 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero aeval monomial rat 2ce5f8cb5368 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsDimZero.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsDimZero.lean#L34-L37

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_aeval_monomial_rat_2ce5f8cb5368 (z : (Σ k, ι k) → Ω) (m : (Σ k, ι k) →₀ ℕ) (q : ℚ) :
    aeval z (monomial m q : MvPolynomial (Σ k, ι k) ℚ) = q • monVal z m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionsDimZero».«aeval_monomial_rat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_aeval_monomial_rat_2ce5f8cb5368
