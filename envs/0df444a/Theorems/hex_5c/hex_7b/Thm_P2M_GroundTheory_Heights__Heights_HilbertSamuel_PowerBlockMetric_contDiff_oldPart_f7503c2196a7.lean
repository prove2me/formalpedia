-- Prove2me | Theorems.hex_5c.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_contDiff_oldPart_f7503c2196a7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_contDiff_oldPart_f7503c2196a7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:01:06.797589+00:00
-- url     : https://prove2.me/theorems/5c7b2df1-96dc-5f08-b3f5-4e718c7c2acc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cont Diff old Part f7503c2196a7: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cont Diff old Part f7503c21
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cont Diff old Part f7503c2196a7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cont Diff old Part f7503c2196a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L487-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L487-L488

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_contDiff_oldPart_f7503c2196a7 {N : ℕ} {n : WithTop ℕ∞} : ContDiff ℝ n (basePart₂ (ι := ι) (N := N)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«contDiff_oldPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_contDiff_oldPart_f7503c2196a7
