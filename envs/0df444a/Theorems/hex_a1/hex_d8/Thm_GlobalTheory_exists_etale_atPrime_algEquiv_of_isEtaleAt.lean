-- Prove2me | Theorems.hex_a1.hex_d8.Thm_GlobalTheory_exists_etale_atPrime_algEquiv_of_isEtaleAt
-- name    : GlobalTheory.exists_etale_atPrime_algEquiv_of_isEtaleAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:16.880745+00:00
-- url     : https://prove2.me/theorems/a1d83cde-102a-581e-a925-0fa4b42431a1
-- title:
--   Global Theory: exists etale at Prime alg Equiv of is Etale At
-- statement:
--   The Global Theory construction uses the exists etale at Prime alg Equiv of is Etale At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalRingOfLocalization.lean#L65-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalRingOfLocalization.lean#L65-L89

import Mathlib
import Definitions.hex_87.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalRingOfLocalization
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

theorem GlobalTheory.exists_etale_atPrime_algEquiv_of_isEtaleAt (R D : Type) [CommRing R] [CommRing D]
    [Algebra R D] [Algebra.FinitePresentation R D] (P' : Ideal D) [P'.IsPrime]
    [Algebra.IsEtaleAt R P'] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A)
      (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] Localization.AtPrime P') := by sorry
