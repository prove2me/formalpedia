-- Prove2me | Theorems.hex_bd.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalGlobalSection_apply_6bb0e080aa4d
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_evalGlobalSection_apply_6bb0e080aa4d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T02:27:19.992803+00:00
-- url     : https://prove2.me/theorems/bd1ca16f-6e61-5f90-8e54-edc6886c40a6
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme eval Global Section apply 6bb0e080aa4d: P2 M Ground Theory Heights  Heights Proj Scheme eval Global Section apply 6bb0e080aa4d
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme eval Global Section apply 6bb0e080aa4d construction uses the P2 M Ground Theory Heights  Heights Proj Scheme eval Global Section apply 6bb0e080aa4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ReducedTensors.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ReducedTensors.lean#L164-L165

import Mathlib
import Definitions.hex_52.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HermitianLattice
import Definitions.hex_98.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_Statements
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_5e.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors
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
  NumberField NumberField.ComplexEmbedding TensorProduct GroundTheory.Arith.SchemeCoh ComplexAt
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
attribute [instance] NormedBundle.instAddCommGroup NormedBundle.instModule NormedBundle.instFinite
  NormedBundle.instProjective
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ} (X : ProjScheme A N) (L : X.X.Modules)

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_evalGlobalSection_apply_6bb0e080aa4d {ρ : A →+* ℂ} (x : X.complexPoints ρ) (s : X.H0 L) :
    X.evalGlobalSection L x s = X.sectionValue x (show X.point x ∈ (⊤ : X.X.Opens) from trivial) s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«evalGlobalSection_apply» := P2M_GroundTheory_Heights__Heights_ProjScheme_evalGlobalSection_apply_6bb0e080aa4d
