-- Prove2me | Theorems.hex_6a.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_exists_val_ne_bd756ba4ff37
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_exists_val_ne_bd756ba4ff37
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:02:09.785149+00:00
-- url     : https://prove2.me/theorems/6a2016cf-ae44-4e22-9e43-4068bb9116a9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric exists val ne bd756ba4ff37: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric exists val ne bd756ba4ff37
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric exists val ne bd756ba4ff37 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric exists val ne bd756ba4ff37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L305-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L305-L354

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_exists_val_ne_bd756ba4ff37 {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m N : ℕ} {v : Fin N → Ω}
    (hv : ∀ j, v j ∈ chartLat y A.a m) (hgen : KH.GeneratesOn y (fun k => (m : ℤ) * A.a k) v)
    {x : (Σ k, ι k) → ℂ} (hx : x ∈ mcPts (mCoordIdeal y)) : ∃ j, val y A m (v j) x ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«exists_val_ne» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_exists_val_ne_bd756ba4ff37
