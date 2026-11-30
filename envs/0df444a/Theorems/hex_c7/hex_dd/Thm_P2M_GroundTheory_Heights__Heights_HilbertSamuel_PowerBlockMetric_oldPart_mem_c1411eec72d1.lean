-- Prove2me | Theorems.hex_c7.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_oldPart_mem_c1411eec72d1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_oldPart_mem_c1411eec72d1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:58:12.665132+00:00
-- url     : https://prove2.me/theorems/c7dd7d8b-52ae-5cbc-8816-045937e5eb59
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric old Part mem c1411eec72d1: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric old Part mem c1411eec72d1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric old Part mem c1411eec72d1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric old Part mem c1411eec72d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L390-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L390-L394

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_oldPart_mem_c1411eec72d1 {y : (Σ k, ι k) → Ω} {N : ℕ} {v : Fin N → Ω} {z : (Σ k, addIdx ι N k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal (addBlock y v))) : basePart₂ z ∈ mcPts (mCoordIdeal y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«oldPart_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_oldPart_mem_c1411eec72d1
