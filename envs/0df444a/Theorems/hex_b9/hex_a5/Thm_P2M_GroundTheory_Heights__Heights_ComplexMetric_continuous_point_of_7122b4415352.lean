-- Prove2me | Theorems.hex_b9.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_continuous_point_of_7122b4415352
-- name    : P2M_GroundTheory_Heights__Heights_ComplexMetric_continuous_point_of_7122b4415352
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:26:26.559138+00:00
-- url     : https://prove2.me/theorems/b9a5f9d6-57fd-55f4-938b-86f4ffa89941
-- title:
--   P2 M Ground Theory Heights  Heights Complex Metric continuous point of 7122b4415352: P2 M Ground Theory Heights  Heights Complex Metric continuous point of 7122b4415352
-- statement:
--   The P2 M Ground Theory Heights  Heights Complex Metric continuous point of 7122b4415352 construction uses the P2 M Ground Theory Heights  Heights Complex Metric continuous point of 7122b4415352 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexMetrics/PRegularContinuous.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexMetrics/PRegularContinuous.lean#L18-L23

import Mathlib
import Definitions.hex_98.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_Statements
import Definitions.hex_de.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_PRegularContinuous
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ComplexMetric

theorem P2M_GroundTheory_Heights__Heights_ComplexMetric_continuous_point_of_7122b4415352 (h₁ : ProjPointContinuous.Statement.{u}) {A : Type u} [CommRing A]
    {N : ℕ} (X : ProjScheme A N) (ρ : A →+* ℂ) : Continuous (X.point (ρ := ρ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComplexMetric».«continuous_point_of» := P2M_GroundTheory_Heights__Heights_ComplexMetric_continuous_point_of_7122b4415352
