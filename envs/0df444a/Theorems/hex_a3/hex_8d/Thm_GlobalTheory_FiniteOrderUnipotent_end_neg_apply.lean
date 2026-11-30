-- Prove2me | Theorems.hex_a3.hex_8d.Thm_GlobalTheory_FiniteOrderUnipotent_end_neg_apply
-- name    : GlobalTheory.FiniteOrderUnipotent.end_neg_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:57.913503+00:00
-- url     : https://prove2.me/theorems/a38d3ce9-bad3-54cf-a2fa-ba995a47df1b
-- title:
--   Finite Order Unipotent: end neg apply
-- statement:
--   The Finite Order Unipotent construction uses the end neg apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L16-L16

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

theorem GlobalTheory.FiniteOrderUnipotent.end_neg_apply (f : AddMonoid.End A) (x : A) : (-f) x = -f x := by sorry
