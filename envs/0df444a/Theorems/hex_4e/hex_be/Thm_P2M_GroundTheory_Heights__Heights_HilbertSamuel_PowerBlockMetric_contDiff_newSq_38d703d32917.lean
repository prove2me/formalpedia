-- Prove2me | Theorems.hex_4e.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_contDiff_newSq_38d703d32917
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_contDiff_newSq_38d703d32917
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:19.137755+00:00
-- url     : https://prove2.me/theorems/4ebe35a2-d37e-5b4c-a9af-8745613c6218
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cont Diff new Sq 38d703d32917: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cont Diff new Sq 38d703d32917
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cont Diff new Sq 38d703d32917 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cont Diff new Sq 38d703d32917 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L483-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L483-L485

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_contDiff_newSq_38d703d32917 {N : ℕ} {n : WithTop ℕ∞} : ContDiff ℝ n (addedBlockNormSq (ι := ι) (N := N)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«contDiff_newSq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_contDiff_newSq_38d703d32917
