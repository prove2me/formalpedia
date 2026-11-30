-- Prove2me | Theorems.hex_b6.hex_ef.Thm_GlobalTheory_Shin_Reg_not_modEq_of_lt
-- name    : GlobalTheory.Shin.Reg.not_modEq_of_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:11:21.317661+00:00
-- url     : https://prove2.me/theorems/b6ef0dc3-ad9f-5be6-98d8-05e811fdfb59
-- title:
--   Reg: not mod Eq of lt
-- statement:
--   The Reg construction uses the not mod Eq of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotModEqOfLt.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotModEqOfLt.lean#L9-L27

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_86.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotModEqOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin

theorem GlobalTheory.Shin.Reg.not_modEq_of_lt {q N k u v : ℕ} (hq : 2 ≤ q) (h : Reg q N k) (huv : u < v) (hv : v < u + N) :
    ¬ k * q ^ v ≡ k * q ^ u [MOD q ^ N - 1] := by sorry
