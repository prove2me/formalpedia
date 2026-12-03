-- Prove2me | Theorems.hex_75.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_nrm_ea4c043c50d3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_nrm_ea4c043c50d3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:26:10.161906+00:00
-- url     : https://prove2.me/theorems/75f94335-842f-59ce-862e-a06d9fa7b482
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff nrm ea4c043c50d3: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff nrm ea4c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff nrm ea4c043c50d3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff nrm ea4c043c50d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L43-L45

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_nrm_ea4c043c50d3 (k : K) {n : WithTop ℕ∞} : ContDiff ℝ n (nrm (ι := ι) k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«contDiff_nrm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_nrm_ea4c043c50d3
