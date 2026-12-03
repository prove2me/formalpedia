-- Prove2me | Theorems.hex_9b.hex_08.Thm_GlobalTheory_PurityLoc_etale_atPrime_of_isIntegrallyClosedIn
-- name    : GlobalTheory.PurityLoc.etale_atPrime_of_isIntegrallyClosedIn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T04:43:33.682924+00:00
-- url     : https://prove2.me/theorems/9b08e58d-20b5-5a9c-b700-839108ab3046
-- title:
--   Purity Loc: etale at Prime of is Integrally Closed In
-- statement:
--   The Purity Loc construction uses the etale at Prime of is Integrally Closed In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAtPrimeOfRegularOfIsIntegrallyClosedIn.lean#L48-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAtPrimeOfRegularOfIsIntegrallyClosedIn.lean#L48-L145

import Mathlib
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureOfIsArtinianRing
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationIntegralClosureEquiv
import Definitions.hex_51.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeOfRegularOfIsIntegrallyClosedIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.PurityLoc

theorem GlobalTheory.PurityLoc.etale_atPrime_of_isIntegrallyClosedIn : ∀ (R C : Type) [CommRing R] [IsDomain R] [CommRing C] [Algebra R C] [Module.Finite R C],
    IsIntegrallyClosedIn C (Localization (Algebra.algebraMapSubmonoid C (nonZeroDivisors R))) →
    ∀ (P : Ideal R) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P) →
    (∀ (P' : Ideal R) [P'.IsPrime], P' ≤ P → P'.height ≤ 1 →
      Algebra.Etale (Localization.AtPrime P') (TensorProduct R (Localization.AtPrime P') C)) →
    Algebra.Etale (Localization.AtPrime P) (TensorProduct R (Localization.AtPrime P) C) := by sorry
