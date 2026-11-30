-- Prove2me | Theorems.hex_54.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_val_spec_1fae38710ee5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_val_spec_1fae38710ee5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:58:02.143171+00:00
-- url     : https://prove2.me/theorems/540b410b-7b44-527a-8b31-2dc4bbb2c6f9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric val spec 1fae38710ee5: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric val spec 1fae38710ee5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric val spec 1fae38710ee5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric val spec 1fae38710ee5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L276-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L276-L286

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_val_spec_1fae38710ee5 {y : (Σ k, ι k) → Ω} {A : HermLine ι} {n : ℕ} {s : Ω} (hs : s ∈ chartLat y A.a n)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) {g h : MRing ι} (hr : IsRep y A.a n s g h) :
    eval z (map (Int.castRingHom ℂ) g) =
      val y A n s z * eval z (map (Int.castRingHom ℂ) h) * (A.h z : ℂ) ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«val_spec» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_val_spec_1fae38710ee5
