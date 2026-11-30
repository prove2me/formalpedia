-- Prove2me | Theorems.hex_9e.hex_8d.Thm_GlobalTheory_EtaleHeightOne_height_one_and_comap_eq_map_C
-- name    : GlobalTheory.EtaleHeightOne.height_one_and_comap_eq_map_C
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:30.381208+00:00
-- url     : https://prove2.me/theorems/9e8dc2b4-331c-5fa7-ae99-0368107b6c56
-- title:
--   Etale Height One: height one and comap eq map C
-- statement:
--   The Etale Height One construction uses the height one and comap eq map C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveLieLatticeDegree.lean#L33-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveLieLatticeDegree.lean#L33-L86

import Mathlib
import Definitions.hex_62.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveLieLatticeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open GlobalTheory GlobalTheory.EtaleHeightOne

theorem GlobalTheory.EtaleHeightOne.height_one_and_comap_eq_map_C : ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (E : Type) [CommRing E] [Algebra A[X] E] [Algebra A E] [IsScalarTower A A[X] E]
    [Algebra.Etale A[X] E] (Q : Ideal E) [Q.IsPrime] (P : Ideal (Localization.AtPrime Q)) [P.IsPrime]
    (a : A), a ≠ 0 → algebraMap A (Localization.AtPrime Q) a ∈ P → P.height ≤ 1 →
    (P.comap (algebraMap A (Localization.AtPrime Q))).height = 1 ∧
      P.comap (algebraMap A[X] (Localization.AtPrime Q)) =
        (P.comap (algebraMap A (Localization.AtPrime Q))).map (Polynomial.C : A →+* A[X]) := by sorry
