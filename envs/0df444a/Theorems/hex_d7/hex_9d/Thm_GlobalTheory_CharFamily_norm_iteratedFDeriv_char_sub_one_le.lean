-- Prove2me | Theorems.hex_d7.hex_9d.Thm_GlobalTheory_CharFamily_norm_iteratedFDeriv_char_sub_one_le
-- name    : GlobalTheory.CharFamily.norm_iteratedFDeriv_char_sub_one_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T11:07:53.825666+00:00
-- url     : https://prove2.me/theorems/d79dbbda-7d58-4f0f-b950-8506e76e1c12
-- title:
--   Char Family: norm iterated FDeriv char sub one le
-- statement:
--   The Char Family construction uses the norm iterated FDeriv char sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPhaseBound.lean#L79-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPhaseBound.lean#L79-L112

import Mathlib
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivRemCompLe
import Definitions.hex_eb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPhaseBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory
open GlobalTheory GlobalTheory.CharFamily
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.CharFamily.norm_iteratedFDeriv_char_sub_one_le (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (fun x : E => Complex.exp (I * (L x : ℂ)) - 1) x‖
      ≤ 2 * ‖L‖ * (1 + ‖x‖) ^ 1 := by sorry
