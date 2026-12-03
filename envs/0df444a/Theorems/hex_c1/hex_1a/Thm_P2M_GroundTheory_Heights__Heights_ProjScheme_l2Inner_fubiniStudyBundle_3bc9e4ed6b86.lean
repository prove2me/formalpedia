-- Prove2me | Theorems.hex_c1.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_l2Inner_fubiniStudyBundle_3bc9e4ed6b86
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_l2Inner_fubiniStudyBundle_3bc9e4ed6b86
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:28:33.527735+00:00
-- url     : https://prove2.me/theorems/c11af831-5acb-5b06-817b-3936cab5d4b7
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme l2 Inner fubini Study Bundle 3bc9e4ed6b86: P2 M Ground Theory Heights  Heights Proj Scheme l2 Inner fubini Study Bundle 3bc9e4ed6b86
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme l2 Inner fubini Study Bundle 3bc9e4ed6b86 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme l2 Inner fubini Study Bundle 3bc9e4ed6b86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization.lean#L228-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization.lean#L228-L231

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

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_l2Inner_fubiniStudyBundle_3bc9e4ed6b86 (hf : FSContinuousFrame.Statement.{0}) (hc : FSNormConj.Statement.{0})
    (n : ℕ) (μ : Measure (CP N)) (σ : K →+* ℂ) (t u) :
    (self (𝓞 K) N).l2Inner (fsBundle hf hc n) μ σ t u = fubiniStudyL2Inner K n μ σ t u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«l2Inner_fubiniStudyBundle» := P2M_GroundTheory_Heights__Heights_ProjScheme_l2Inner_fubiniStudyBundle_3bc9e4ed6b86
