-- Prove2me | Theorems.hex_4c.hex_93.Thm_P2M_GroundTheory_Heights__Heights_NormedMetric_integers_norm_one_7a387513ba04
-- name    : P2M_GroundTheory_Heights__Heights_NormedMetric_integers_norm_one_7a387513ba04
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T02:27:21.618699+00:00
-- url     : https://prove2.me/theorems/4c9340f3-86fd-53ea-80cb-e809004f3f58
-- title:
--   P2 M Ground Theory Heights  Heights Normed Metric integers norm one 7a387513ba04: P2 M Ground Theory Heights  Heights Normed Metric integers norm one 7a387513ba04
-- statement:
--   The P2 M Ground Theory Heights  Heights Normed Metric integers norm one 7a387513ba04 construction uses the P2 M Ground Theory Heights  Heights Normed Metric integers norm one 7a387513ba04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ReducedTensors.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ReducedTensors.lean#L58-L62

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
variable (K : Type*) [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_NormedMetric_integers_norm_one_7a387513ba04 (σ : K →+* ℂ) :
    (NormedMetric.integers K).norm σ ((1 : ComplexAt σ) ⊗ₜ[𝓞 K] (1 : 𝓞 K)) = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NormedMetric».«integers_norm_one» := P2M_GroundTheory_Heights__Heights_NormedMetric_integers_norm_one_7a387513ba04
