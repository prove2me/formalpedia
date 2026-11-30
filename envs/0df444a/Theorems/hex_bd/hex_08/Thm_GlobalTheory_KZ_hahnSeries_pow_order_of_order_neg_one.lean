-- Prove2me | Theorems.hex_bd.hex_08.Thm_GlobalTheory_KZ_hahnSeries_pow_order_of_order_neg_one
-- name    : GlobalTheory.KZ.hahnSeries_pow_order_of_order_neg_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:41:33.968802+00:00
-- url     : https://prove2.me/theorems/bd08c191-1b25-43b9-a796-6acfcc5fe9c2
-- title:
--   KZ: hahn Series pow order of order neg one
-- statement:
--   The KZ construction uses the hahn Series pow order of order neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerJInvariantTranscendental.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerJInvariantTranscendental.lean#L15-L29

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerJInvariantTranscendental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.hahnSeries_pow_order_of_order_neg_one {Ω : Type} [Field Ω] {h : HahnSeries ℚ Ω}
    (h1 : h.coeff (-1) = 1) (ho : h.order = -1) (n : ℕ) :
    (h ^ n).order = -(n : ℚ) ∧ (h ^ n).coeff (-(n : ℚ)) = 1 := by sorry
