-- Prove2me | Theorems.hex_7d.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_cross_44449e830c7f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_cross_44449e830c7f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:01:14.646267+00:00
-- url     : https://prove2.me/theorems/7da3da6f-7b41-54cb-92d0-d32a6d12a19b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cross 44449e830c7f: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cross 44449e830c7f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cross 44449e830c7f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric cross 44449e830c7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L233-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L233-L250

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_cross_44449e830c7f {y : (Σ k, ι k) → Ω} {a : K → ℤ} {n : ℕ} {s : Ω} {g h g' h' : MRing ι}
    (hr : IsRep y a n s g h) (hr' : IsRep y a n s g' h') {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal y)) :
    eval z (map (Int.castRingHom ℂ) g) * eval z (map (Int.castRingHom ℂ) h') =
      eval z (map (Int.castRingHom ℂ) g') * eval z (map (Int.castRingHom ℂ) h) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«cross» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_cross_44449e830c7f
