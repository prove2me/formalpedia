-- Prove2me | Theorems.hex_bc.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_metric_ne_1a0d05c077b6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_metric_ne_1a0d05c077b6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:12.168151+00:00
-- url     : https://prove2.me/theorems/bcb625f4-2fe8-5bf0-b9b0-13c5e290fcef
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric metric ne 1a0d05c077b6: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric metric ne 1a0d05c077b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric metric ne 1a0d05c077b6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric metric ne 1a0d05c077b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L265-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L265-L267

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_metric_ne_1a0d05c077b6 {A : HermLine ι} {P : Ideal (MRing ι)} {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) (n : ℕ) :
    (A.h z : ℂ) ^ n ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«metric_ne» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_metric_ne_1a0d05c077b6
