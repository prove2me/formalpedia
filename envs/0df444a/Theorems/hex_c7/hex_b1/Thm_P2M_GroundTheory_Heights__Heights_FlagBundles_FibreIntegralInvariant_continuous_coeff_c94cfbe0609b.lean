-- Prove2me | Theorems.hex_c7.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_continuous_coeff_c94cfbe0609b
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_continuous_coeff_c94cfbe0609b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:42.018324+00:00
-- url     : https://prove2.me/theorems/c7b179cc-85c7-4c81-8e25-dd7791fdf0f5
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant continuous coeff c94cfbe0609b: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant continuous coeff c94c
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant continuous coeff c94cfbe0609b construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant continuous coeff c94cfbe0609b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L178-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L178-L180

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_continuous_coeff_c94cfbe0609b (k : ℕ) (μ : Fin 3 →₀ ℕ) : Continuous (coeff μ (fibreQ k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«continuous_coeff» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_continuous_coeff_c94cfbe0609b
