-- Prove2me | Theorems.hex_67.hex_17.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_eval_rename_old_a9cec49d124d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_eval_rename_old_a9cec49d124d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:13.290132+00:00
-- url     : https://prove2.me/theorems/671700b5-9f12-51e2-9120-80e3d0124cb5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric eval rename old a9cec49d124d: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric eval rename old a9cec49d124d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric eval rename old a9cec49d124d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric eval rename old a9cec49d124d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L385-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L385-L388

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_eval_rename_old_a9cec49d124d {N : ℕ} (z : (Σ k, addIdx ι N k) → ℂ) (f : MRing ι) :
    eval z (map (Int.castRingHom ℂ) (rename (oldIdx N) f)) = eval (basePart₂ z) (map (Int.castRingHom ℂ) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«eval_rename_old» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_eval_rename_old_a9cec49d124d
