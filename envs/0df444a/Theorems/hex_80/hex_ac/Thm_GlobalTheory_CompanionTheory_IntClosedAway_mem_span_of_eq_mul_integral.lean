-- Prove2me | Theorems.hex_80.hex_ac.Thm_GlobalTheory_CompanionTheory_IntClosedAway_mem_span_of_eq_mul_integral
-- name    : GlobalTheory.CompanionTheory.IntClosedAway.mem_span_of_eq_mul_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:57:51.58325+00:00
-- url     : https://prove2.me/theorems/80aca9d0-fc46-4d14-ac18-8e9a18fad29d
-- title:
--   Int Closed Away: mem span of eq mul integral
-- statement:
--   The Int Closed Away construction uses the mem span of eq mul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsIntegrallyClosedOfReducedQuotientLocalization.lean#L7-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsIntegrallyClosedOfReducedQuotientLocalization.lean#L7-L30

import Mathlib
import Definitions.hex_d3.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntegrallyClosedOfReducedQuotientLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IntClosedAway
open Polynomial

theorem GlobalTheory.CompanionTheory.IntClosedAway.mem_span_of_eq_mul_integral {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (t a : A) (hred : IsReduced (A ⧸ Ideal.span {t})) (z : K)
    (hz : IsIntegral A z) (h : algebraMap A K a = algebraMap A K t * z) :
    a ∈ Ideal.span {t} := by sorry
