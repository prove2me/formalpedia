-- Prove2me | Theorems.hex_79.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_exists_isometry_c58898eb265f
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_exists_isometry_c58898eb265f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:32.924536+00:00
-- url     : https://prove2.me/theorems/795a8467-6a74-4e97-bf73-cf55f9ecab71
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant exists isometry c58898eb265f: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant exists isometry c58898
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant exists isometry c58898eb265f construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant exists isometry c58898eb265f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L119-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L119-L128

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_exists_isometry_c58898eb265f (a : E3) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, a = ‖a‖ • R (EuclideanSpace.single 2 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«exists_isometry» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_exists_isometry_c58898eb265f
