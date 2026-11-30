-- Prove2me | Theorems.hex_6e.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_eq_of_sameOrbit_1ce115b5cd36
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_eq_of_sameOrbit_1ce115b5cd36
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:02:59.366154+00:00
-- url     : https://prove2.me/theorems/6e5d53e4-f789-50ab-a045-25e917c19b34
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit eq of same Orbit 1ce115b5cd36: P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit eq of same Orbit 1ce115b5cd36
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit eq of same Orbit 1ce115b5cd36 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit eq of same Orbit 1ce115b5cd36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveEmbedOrbit.lean#L26-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveEmbedOrbit.lean#L26-L43

import Mathlib
import Definitions.hex_87.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveEmbedOrbit
import Definitions.hex_76.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveOrbitEmbedding
import Definitions.hex_b3.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveEmbedOrbit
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
open GroundTheory.Heights₂.Heights.Targets.CurveEmbedOrbit

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_eq_of_sameOrbit_1ce115b5cd36 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} (hB : Birational y) {σ τ : Ω →+* ℂ}
    (hst : SameOrbit (fun p => σ (y p)) (fun p => τ (y p))) : σ = τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveEmbedOrbit».«eq_of_sameOrbit» := P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_eq_of_sameOrbit_1ce115b5cd36
