-- Prove2me | Theorems.hex_cc.hex_63.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_newL_apply_6e84f555a78d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_newL_apply_6e84f555a78d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T01:15:11.303285+00:00
-- url     : https://prove2.me/theorems/cc63a90c-ef5f-52e4-b8cb-240661584b12
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension new L apply 6e84f555a78d: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension new L apply 6e84f555
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension new L apply 6e84f555a78d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension new L apply 6e84f555a78d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L197-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L197-L197

import Mathlib
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_newL_apply_6e84f555a78d {N : ℕ} (z : (Σ k, addIdx ι N k) → ℂ) (j : Fin N) : newL ι N z j = z ⟨none, j⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«newL_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_newL_apply_6e84f555a78d
