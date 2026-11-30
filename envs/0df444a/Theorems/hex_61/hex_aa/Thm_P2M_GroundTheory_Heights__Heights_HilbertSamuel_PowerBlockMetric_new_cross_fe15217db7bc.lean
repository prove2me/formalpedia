-- Prove2me | Theorems.hex_61.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_new_cross_fe15217db7bc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_new_cross_fe15217db7bc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:40:09.277632+00:00
-- url     : https://prove2.me/theorems/61aa2c37-0213-5011-8b20-85315c36f75e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric new cross fe15217db7bc: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric new cross fe15217db7bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric new cross fe15217db7bc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric new cross fe15217db7bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L396-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L396-L424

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_new_cross_fe15217db7bc {y : (Σ k, ι k) → Ω} {a : K → ℤ} {n N : ℕ} {v : Fin N → Ω} {j j' : Fin N}
    {g h g' h' : MRing ι} (hr : IsRep y a n (v j) g h) (hr' : IsRep y a n (v j') g' h')
    {z : (Σ k, addIdx ι N k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (addBlock y v))) :
    z ⟨none, j⟩ * (eval (basePart₂ z) (map (Int.castRingHom ℂ) g') *
        eval (basePart₂ z) (map (Int.castRingHom ℂ) h)) =
      z ⟨none, j'⟩ * (eval (basePart₂ z) (map (Int.castRingHom ℂ) g) *
        eval (basePart₂ z) (map (Int.castRingHom ℂ) h')) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«new_cross» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_new_cross_fe15217db7bc
