-- Prove2me | Theorems.hex_ae.hex_33.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_eq_laplacian_32a06e3c8453
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_eq_laplacian_32a06e3c8453
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:13.944533+00:00
-- url     : https://prove2.me/theorems/ae336b75-e1f8-41a1-a0c1-b31b9156206b
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles ddc Density eq laplacian 32a06e3c8453: P2 M Ground Theory Heights  Heights Flag Bundles ddc Density eq laplacian 32a06e3c8453
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles ddc Density eq laplacian 32a06e3c8453 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles ddc Density eq laplacian 32a06e3c8453 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PCompactPairCurveForm.lean#L18-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PCompactPairCurveForm.lean#L18-L55

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_e2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PCompactPairCurveForm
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
open MeasureTheory
open scoped ComplexConjugate

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_eq_laplacian_32a06e3c8453 (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) (z : ℂ) :
    ddcDensity f z = (2 * Real.pi)⁻¹ * InnerProductSpace.laplacianWithin f Set.univ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«ddcDensity_eq_laplacian» := P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_eq_laplacian_32a06e3c8453
