-- Prove2me | Theorems.hex_a1.hex_d2.Thm_GlobalTheory_T_etale_atPrime_of_regular_of_isIntegrallyClosedIn
-- name    : GlobalTheory.T.etale_atPrime_of_regular_of_isIntegrallyClosedIn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:04:19.566648+00:00
-- url     : https://prove2.me/theorems/a1d2c61c-60ee-5519-aa0e-383791fdfaec
-- title:
--   T: etale at Prime of regular of is Integrally Closed In
-- statement:
--   The T construction uses the etale at Prime of regular of is Integrally Closed In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAtPrimeOfRegularOfIsIntegrallyClosedInStatement.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAtPrimeOfRegularOfIsIntegrallyClosedInStatement.lean#L6-L12

import Mathlib
import Definitions.hex_51.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeOfRegularOfIsIntegrallyClosedIn
import Mathlib
import Definitions.hex_d2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeOfRegularOfIsIntegrallyClosedInStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_atPrime_of_regular_of_isIntegrallyClosedIn : ∀ (R C : Type) [CommRing R] [IsDomain R] [CommRing C] [Algebra R C] [Module.Finite R C],
    IsIntegrallyClosedIn C (Localization (Algebra.algebraMapSubmonoid C (nonZeroDivisors R))) →
    ∀ (P : Ideal R) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P) →
    (∀ (P' : Ideal R) [P'.IsPrime], P' ≤ P → P'.height ≤ 1 →
      Algebra.Etale (Localization.AtPrime P') (TensorProduct R (Localization.AtPrime P') C)) →
    Algebra.Etale (Localization.AtPrime P) (TensorProduct R (Localization.AtPrime P) C) := by sorry
