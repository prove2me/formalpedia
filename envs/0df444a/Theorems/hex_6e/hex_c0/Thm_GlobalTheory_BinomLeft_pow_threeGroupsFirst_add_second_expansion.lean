-- Prove2me | Theorems.hex_6e.hex_c0.Thm_GlobalTheory_BinomLeft_pow_threeGroupsFirst_add_second_expansion
-- name    : GlobalTheory.BinomLeft.pow_threeGroupsFirst_add_second_expansion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:55:36.559173+00:00
-- url     : https://prove2.me/theorems/6ec0f1a9-1fb7-54ab-b22f-263c64b36984
-- title:
--   Binom Left: pow three Groups First add second expansion
-- statement:
--   The Binom Left construction uses the pow three Groups First add second expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowFirstAddSecondThreeGroups.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowFirstAddSecondThreeGroups.lean#L15-L21

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowFirstAddSecondThreeGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.BinomLeft
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.BinomLeft.pow_threeGroupsFirst_add_second_expansion (i : Fin d) (k : ℕ) :
    ((x1 i + x2 i : MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R)) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        monomial (Finsupp.single (Sum.inl i) j + Finsupp.single (Sum.inr (Sum.inl i)) (k - j)) (k.choose j : R) := by sorry
