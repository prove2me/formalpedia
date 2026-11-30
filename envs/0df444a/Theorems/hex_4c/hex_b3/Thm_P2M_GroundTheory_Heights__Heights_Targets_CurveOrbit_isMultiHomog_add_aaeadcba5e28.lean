-- Prove2me | Theorems.hex_4c.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_isMultiHomog_add_aaeadcba5e28
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_isMultiHomog_add_aaeadcba5e28
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:55:19.203263+00:00
-- url     : https://prove2.me/theorems/4cb313ed-65cb-4b85-9a2b-1e5e56ca54ad
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Orbit is Multi Homog add aaeadcba5e28: P2 M Ground Theory Heights  Heights Targets Curve Orbit is Multi Homog add aaeadcba5e28
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Orbit is Multi Homog add aaeadcba5e28 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Orbit is Multi Homog add aaeadcba5e28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveOrbitEmbedding.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveOrbitEmbedding.lean#L28-L34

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_isMultiHomog_add_aaeadcba5e28 {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f + g) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveOrbit».«isMultiHomog_add» := P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_isMultiHomog_add_aaeadcba5e28
