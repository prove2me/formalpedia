-- Prove2me | Theorems.hex_a5.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurePreserving_pair_d210f6879ca8
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurePreserving_pair_d210f6879ca8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:53:57.808086+00:00
-- url     : https://prove2.me/theorems/a576be4d-3cf8-55b4-a883-6d6f20234fbe
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant measure Preserving pair d210f6879ca8: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant measure Preser
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant measure Preserving pair d210f6879ca8 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant measure Preserving pair d210f6879ca8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L111-L113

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurePreserving_pair_d210f6879ca8 (R : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (Prod.map (sphereMap R) (sphereMap R)) pairMeasure pairMeasure := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«measurePreserving_pair» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurePreserving_pair_d210f6879ca8
