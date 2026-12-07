-- Prove2me | Theorems.hex_69.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_absNorm_span_natCast_quadratic_bcbd7c0916c2
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_absNorm_span_natCast_quadratic_bcbd7c0916c2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:07.32549+00:00
-- url     : https://prove2.me/theorems/69dc9b83-4f32-5741-b7fd-20c65a829b45
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg abs Norm span nat Cast quadratic bcbd7c0916c2: P2 M Ground Theory Heights  Heights Chowla Selberg abs Norm span nat Cast quadratic bcbd7c0916c2
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg abs Norm span nat Cast quadratic bcbd7c0916c2 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg abs Norm span nat Cast quadratic bcbd7c0916c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrimes.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrimes.lean#L11-L13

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_absNorm_span_natCast_quadratic_bcbd7c0916c2 (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«absNorm_span_natCast_quadratic» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_absNorm_span_natCast_quadratic_bcbd7c0916c2
