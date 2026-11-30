-- Prove2me | Theorems.hex_af.hex_d3.Thm_GlobalTheory_tensor_localization_atPrime_isDomain_of_isLocalRing_etale
-- name    : GlobalTheory.tensor_localization_atPrime_isDomain_of_isLocalRing_etale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:33.694625+00:00
-- url     : https://prove2.me/theorems/afd34e9a-c222-5666-af99-553e93f4d53f
-- title:
--   Global Theory: tensor localization at Prime is Domain of is Local Ring etale
-- statement:
--   The Global Theory construction uses the tensor localization at Prime is Domain of is Local Ring etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorLocalizationAtPrimeIsDomainOfIsLocalRingEt.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorLocalizationAtPrimeIsDomainOfIsLocalRingEt.lean#L9-L40

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeIsDomainIsIntegrallyClos
import Definitions.hex_fb.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLocalizationAtPrimeIsDomainOfIsLocalRingEt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.tensor_localization_atPrime_isDomain_of_isLocalRing_etale :
    ∀ (P R E : Type) [CommRing P] [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra P R]
      [CommRing E] [Algebra P E] [Algebra.Etale P E] (Q : Ideal E) [Q.IsPrime],
      IsLocalRing (TensorProduct P R (Localization.AtPrime Q)) →
        IsDomain (TensorProduct P R (Localization.AtPrime Q)) := by sorry
