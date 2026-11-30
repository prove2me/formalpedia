-- Prove2me | Theorems.hex_89.hex_30.Thm_GlobalTheory_localization_integralClosure_isDomain_isIntegrallyClosed
-- name    : GlobalTheory.localization_integralClosure_isDomain_isIntegrallyClosed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:14.131012+00:00
-- url     : https://prove2.me/theorems/893003ee-e859-5f82-ab02-89450564a2fa
-- title:
--   Global Theory: localization integral Closure is Domain is Integrally Closed
-- statement:
--   The Global Theory construction uses the localization integral Closure is Domain is Integrally Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationIntegralClosureArtinianReducedDomain.lean#L35-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationIntegralClosureArtinianReducedDomain.lean#L35-L167

import Mathlib
import Definitions.hex_66.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationIntegralClosureArtinianReducedDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory
open Polynomial

theorem GlobalTheory.localization_integralClosure_isDomain_isIntegrallyClosed
    (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [IsArtinianRing A] [IsReduced A]
    (Q : Ideal (integralClosure R A)) [Q.IsPrime] :
    IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by sorry
