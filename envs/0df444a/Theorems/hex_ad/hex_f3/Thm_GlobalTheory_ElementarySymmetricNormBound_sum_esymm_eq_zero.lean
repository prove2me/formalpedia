-- Prove2me | Theorems.hex_ad.hex_f3.Thm_GlobalTheory_ElementarySymmetricNormBound_sum_esymm_eq_zero
-- name    : GlobalTheory.ElementarySymmetricNormBound.sum_esymm_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:14.843818+00:00
-- url     : https://prove2.me/theorems/adf31682-8ee5-4f9f-a7a6-a77043e3a75b
-- title:
--   Elementary Symmetric Norm Bound: sum esymm eq zero
-- statement:
--   The Elementary Symmetric Norm Bound construction uses the sum esymm eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormUnitLeOfEsymm.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormUnitLeOfEsymm.lean#L7-L16

import Mathlib
import Definitions.hex_e4.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormUnitLeOfEsymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ElementarySymmetricNormBound
open Polynomial

theorem GlobalTheory.ElementarySymmetricNormBound.sum_esymm_eq_zero (s : Multiset ℂ) (x : ℂ) (hx : x ∈ s) :
    ∑ j ∈ Finset.range (Multiset.card s + 1),
      (-1) ^ j * (s.esymm j * x ^ (Multiset.card s - j)) = 0 := by sorry
