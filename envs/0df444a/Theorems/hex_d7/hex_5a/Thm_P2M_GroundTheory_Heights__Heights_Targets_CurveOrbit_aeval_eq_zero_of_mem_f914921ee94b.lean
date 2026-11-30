-- Prove2me | Theorems.hex_d7.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_aeval_eq_zero_of_mem_f914921ee94b
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_aeval_eq_zero_of_mem_f914921ee94b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:02:27.709943+00:00
-- url     : https://prove2.me/theorems/d75ad3b7-9720-498b-91f9-347671ab6d65
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Orbit aeval eq zero of mem f914921ee94b: P2 M Ground Theory Heights  Heights Targets Curve Orbit aeval eq zero of mem f914921ee94b
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Orbit aeval eq zero of mem f914921ee94b construction uses the P2 M Ground Theory Heights  Heights Targets Curve Orbit aeval eq zero of mem f914921ee94b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveOrbitEmbedding.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveOrbitEmbedding.lean#L62-L68

import Mathlib
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_d2.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotMemOfNonZeroDivisor
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_76.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveOrbitEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GroundTheory.Heights₂.Heights.Inter
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveOrbit
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_aeval_eq_zero_of_mem_f914921ee94b (y : (Σ k, ι k) → Ω) {f : MRing ι} (hf : f ∈ mCoordIdeal y) : aeval y f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveOrbit».«aeval_eq_zero_of_mem» := P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_aeval_eq_zero_of_mem_f914921ee94b
