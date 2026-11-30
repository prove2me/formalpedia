-- Prove2me | Theorems.hex_8d.hex_64.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_toSphere_map_33a50043f37d
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_toSphere_map_33a50043f37d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:41:51.776558+00:00
-- url     : https://prove2.me/theorems/8d64c775-f576-45db-b794-7360f88486d0
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant to Sphere map 33a50043f37d: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant to Sphere map 33a50043f3
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant to Sphere map 33a50043f37d construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant to Sphere map 33a50043f37d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L70-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L70-L102

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_toSphere_map_33a50043f37d (R : E3 ≃ₗᵢ[ℝ] E3) :
    ((volume : Measure E3).toSphere).map (sphereMap R) = (volume : Measure E3).toSphere := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«toSphere_map» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_toSphere_map_33a50043f37d
