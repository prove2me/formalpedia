-- Prove2me | Theorems.hex_b8.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ramified_eq_span_sqrtDiscr_ebc1bca87c80
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ramified_eq_span_sqrtDiscr_ebc1bca87c80
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:31.794805+00:00
-- url     : https://prove2.me/theorems/b8d18b2b-2fd8-5532-9e53-c7b8d70e8657
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg ramified eq span sqrt Discr ebc1bca87c80: P2 M Ground Theory Heights  Heights Chowla Selberg ramified eq span sqrt Discr ebc1bca87c80
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg ramified eq span sqrt Discr ebc1bca87c80 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg ramified eq span sqrt Discr ebc1bca87c80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrimes.lean#L15-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrimes.lean#L15-L84

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global.Quadratic
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ramified_eq_span_sqrtDiscr_ebc1bca87c80 {d : ℕ} (hd : d.Prime) (hdisc : discr K = -(d : ℤ))
    (𝔭 : Ideal (𝓞 K)) [h𝔭 : 𝔭.IsPrime] (hN : (Ideal.absNorm 𝔭).Prime)
    (h2 : 𝔭 ^ 2 = Ideal.span {((Ideal.absNorm 𝔭 : ℕ) : 𝓞 K)}) :
    𝔭 = Ideal.span {sqrtDiscr K} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ramified_eq_span_sqrtDiscr» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ramified_eq_span_sqrtDiscr_ebc1bca87c80
