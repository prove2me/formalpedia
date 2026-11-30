-- Prove2me | Theorems.hex_8c.hex_90.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_neg_9df12c31b10f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_neg_9df12c31b10f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:02:45.403505+00:00
-- url     : https://prove2.me/theorems/8c90a0e4-9e3a-479e-a71b-217fb9571efa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog neg 9df12c31b10f: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog neg 9df12c31b10f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog neg 9df12c31b10f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog neg 9df12c31b10f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L32-L33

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_neg_9df12c31b10f {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) : IsMultiHomog (-f) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«homog_neg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_neg_9df12c31b10f
