-- Prove2me | Theorems.hex_c7.hex_57.Thm_GlobalTheory_maximalIdeal_localization_eq_span_of_reduced_artinian
-- name    : GlobalTheory.maximalIdeal_localization_eq_span_of_reduced_artinian
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:45:47.278938+00:00
-- url     : https://prove2.me/theorems/c757b301-60ae-4082-802b-72f79c5a53af
-- title:
--   Global Theory: maximal Ideal localization eq span of reduced artinian
-- statement:
--   The Global Theory construction uses the maximal Ideal localization eq span of reduced artinian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealLocalizationEqSpanOfReducedArtinianA.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealLocalizationEqSpanOfReducedArtinianA.lean#L31-L49

import Mathlib
import Definitions.hex_3a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealLocalizationEqSpanOfReducedArtinianA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.maximalIdeal_localization_eq_span_of_reduced_artinian :
    ∀ (R : Type) [CommRing R] (T : R), IsReduced (R ⧸ Ideal.span {T}) → IsArtinianRing (R ⧸ Ideal.span {T}) → ∀ (n : Ideal R) [n.IsPrime], T ∈ n → IsLocalRing.maximalIdeal (Localization.AtPrime n) = Ideal.span {algebraMap R (Localization.AtPrime n) T} := by sorry
