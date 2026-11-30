-- Prove2me | Theorems.hex_c9.hex_97.Thm_GlobalTheory_FiniteOrderUnipotent_end_add_apply
-- name    : GlobalTheory.FiniteOrderUnipotent.end_add_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:32:13.347947+00:00
-- url     : https://prove2.me/theorems/c997736a-ed82-47ff-b4f8-94f9fc228855
-- title:
--   Finite Order Unipotent: end add apply
-- statement:
--   The Finite Order Unipotent construction uses the end add apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L12-L12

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

theorem GlobalTheory.FiniteOrderUnipotent.end_add_apply (f h : AddMonoid.End A) (x : A) : (f + h) x = f x + h x := by sorry
