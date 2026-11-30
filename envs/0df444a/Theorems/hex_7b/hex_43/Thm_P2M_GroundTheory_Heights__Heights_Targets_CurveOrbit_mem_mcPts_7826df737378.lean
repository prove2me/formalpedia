-- Prove2me | Theorems.hex_7b.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_mem_mcPts_7826df737378
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_mem_mcPts_7826df737378
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:22:23.96924+00:00
-- url     : https://prove2.me/theorems/7b432b96-f181-4ff2-9708-013738e8104c
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Orbit mem mc Pts 7826df737378: P2 M Ground Theory Heights  Heights Targets Curve Orbit mem mc Pts 7826df737378
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Orbit mem mc Pts 7826df737378 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Orbit mem mc Pts 7826df737378 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveOrbitEmbedding.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveOrbitEmbedding.lean#L86-L88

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_mem_mcPts_7826df737378 (σ : Ω →+* ℂ) (y : (Σ k, ι k) → Ω) {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    (fun p => σ (y p)) ∈ mcPts (mCoordIdeal y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveOrbit».«mem_mcPts» := P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_mem_mcPts_7826df737378
