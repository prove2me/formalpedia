-- Prove2me | Theorems.hex_b9.hex_69.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_l2Inner_eq_fubiniStudyL2Inner_a070ad7caf3d
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_l2Inner_eq_fubiniStudyL2Inner_a070ad7caf3d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:28:35.661507+00:00
-- url     : https://prove2.me/theorems/b96983c8-d0a2-51e5-83b9-b0e884a4d85e
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme l2 Inner eq fubini Study L2 Inner a070ad7caf3d: P2 M Ground Theory Heights  Heights Proj Scheme l2 Inner eq fubini Study L2 Inner a070ad7caf3d
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme l2 Inner eq fubini Study L2 Inner a070ad7caf3d construction uses the P2 M Ground Theory Heights  Heights Proj Scheme l2 Inner eq fubini Study L2 Inner a070ad7caf3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization.lean#L220-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization.lean#L220-L224

import Mathlib
import Definitions.hex_5e.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_65.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafAlt
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MeasureTheory
  NumberField TensorProduct GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ProjScheme
open SectionsLatticeFS
variable {A : Type u} [CommRing A] {N : ℕ}
variable (K : Type) [Field K] [NumberField K]
variable {K}
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_l2Inner_eq_fubiniStudyL2Inner_a070ad7caf3d {n : ℕ} (m : (self (𝓞 K) N).ContinuousMetric (twistN (𝓞 K) N n))
    (hm : ∀ ρ x s, m.norm ρ x s = fsFibreNorm n ρ x s) (μ : Measure (CP N)) (σ : K →+* ℂ) (t u) :
    (self (𝓞 K) N).l2Inner ⟨twistN (𝓞 K) N n, isInvertibleSheaf_twistN n, m⟩ μ σ t u =
      fubiniStudyL2Inner K n μ σ t u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«l2Inner_eq_fubiniStudyL2Inner» := P2M_GroundTheory_Heights__Heights_ProjScheme_l2Inner_eq_fubiniStudyL2Inner_a070ad7caf3d
