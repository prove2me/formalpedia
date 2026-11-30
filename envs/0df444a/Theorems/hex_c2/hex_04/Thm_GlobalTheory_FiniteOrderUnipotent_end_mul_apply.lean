-- Prove2me | Theorems.hex_c2.hex_04.Thm_GlobalTheory_FiniteOrderUnipotent_end_mul_apply
-- name    : GlobalTheory.FiniteOrderUnipotent.end_mul_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:36:17.197512+00:00
-- url     : https://prove2.me/theorems/c2049507-5ad4-4cad-910b-2fb62d48bcd9
-- title:
--   Finite Order Unipotent: end mul apply
-- statement:
--   The Finite Order Unipotent construction uses the end mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L10-L10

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

theorem GlobalTheory.FiniteOrderUnipotent.end_mul_apply (f h : AddMonoid.End A) (x : A) : (f * h) x = f (h x) := by sorry
