-- Prove2me | Theorems.hex_a1.hex_2c.Thm_GlobalTheory_FiniteOrderUnipotent_end_zero_apply
-- name    : GlobalTheory.FiniteOrderUnipotent.end_zero_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:32:01.722198+00:00
-- url     : https://prove2.me/theorems/a12ce5ba-29c3-47df-b642-4965252fd9d5
-- title:
--   Finite Order Unipotent: end zero apply
-- statement:
--   The Finite Order Unipotent construction uses the end zero apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L18-L18

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]

theorem GlobalTheory.FiniteOrderUnipotent.end_zero_apply (x : A) : (0 : AddMonoid.End A) x = 0 := by sorry
