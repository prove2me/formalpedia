-- Prove2me | Theorems.hex_c1.hex_06.Thm_GlobalTheory_Nef_homogenize_multiset_prod_X_sub_C
-- name    : GlobalTheory.Nef.homogenize_multiset_prod_X_sub_C
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T01:03:25.157821+00:00
-- url     : https://prove2.me/theorems/c106a083-d21a-48ac-83b5-da730415f79e
-- title:
--   Nef: homogenize multiset prod X sub C
-- statement:
--   The Nef construction uses the homogenize multiset prod X sub C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BinaryFormSplits.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BinaryFormSplits.lean#L28-L38

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_66.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BinaryFormSplits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
open GlobalTheory GlobalTheory.Nef

theorem GlobalTheory.Nef.homogenize_multiset_prod_X_sub_C {E : Type} [Field E] (R : Multiset E) :
    Polynomial.homogenize (R.map fun a => Polynomial.X - Polynomial.C a).prod (Multiset.card R)
      = (R.map fun a => MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1).prod := by sorry
