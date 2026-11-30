-- Prove2me | Theorems.hex_89.hex_91.Thm_GlobalTheory_T_height_one_contraction_of_etale_prime
-- name    : GlobalTheory.T.height_one_contraction_of_etale_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:26:17.597865+00:00
-- url     : https://prove2.me/theorems/89915b7a-fe55-46d8-8bd5-dde72032ba80
-- title:
--   T: height one contraction of etale prime
-- statement:
--   The T construction uses the height one contraction of etale prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightOneContractionOfEtalePrime.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightOneContractionOfEtalePrime.lean#L6-L13

import Mathlib
import Definitions.hex_62.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveLieLatticeDegree
import Mathlib
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOneContractionOfEtalePrime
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

theorem GlobalTheory.T.height_one_contraction_of_etale_prime : ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (E : Type) [CommRing E] [Algebra A[X] E] [Algebra A E] [IsScalarTower A A[X] E]
    [Algebra.Etale A[X] E] (Q : Ideal E) [Q.IsPrime] (P : Ideal (Localization.AtPrime Q)) [P.IsPrime]
    (a : A), a ≠ 0 → algebraMap A (Localization.AtPrime Q) a ∈ P → P.height ≤ 1 →
    (P.comap (algebraMap A (Localization.AtPrime Q))).height = 1 ∧
      P.comap (algebraMap A[X] (Localization.AtPrime Q)) =
        (P.comap (algebraMap A (Localization.AtPrime Q))).map (Polynomial.C : A →+* A[X]) := by sorry
