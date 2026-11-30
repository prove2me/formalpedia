-- Prove2me | Theorems.hex_b9.hex_21.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_leviForm_congr_0ea99d295a3a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_leviForm_congr_0ea99d295a3a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:39:31.585244+00:00
-- url     : https://prove2.me/theorems/b9214480-0423-57ef-8046-ffa083521d48
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric levi Form congr 0ea99d295a3a: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric levi Form congr 0ea99d295a3a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric levi Form congr 0ea99d295a3a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric levi Form congr 0ea99d295a3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L459-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L459-L465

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_leviForm_congr_0ea99d295a3a {E : Type} [Fintype E] {φ ψ : (E → ℂ) → ℝ} {z : E → ℂ} (h : φ =ᶠ[𝓝 z] ψ)
    (w : E → ℂ) : leviForm φ z w = leviForm ψ z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«leviForm_congr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_leviForm_congr_0ea99d295a3a
