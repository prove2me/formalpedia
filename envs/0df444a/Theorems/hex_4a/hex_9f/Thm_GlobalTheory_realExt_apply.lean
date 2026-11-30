-- Prove2me | Theorems.hex_4a.hex_9f.Thm_GlobalTheory_realExt_apply
-- name    : GlobalTheory.realExt_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:16:03.704941+00:00
-- url     : https://prove2.me/theorems/4a9f6cb8-1d6c-4fef-ab48-81b0b9abef40
-- title:
--   Global Theory: real Ext apply
-- statement:
--   The Global Theory construction uses the real Ext apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsBimultiplicativeOfSecondQuotConst.lean#L283-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsBimultiplicativeOfSecondQuotConst.lean#L283-L287

import Mathlib
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Module TensorProduct
open GlobalTheory
variable {X : Type*} [AddCommGroup X]

theorem GlobalTheory.realExt_apply (Q : QuadraticMap ℤ X ℝ) (v : ℝ ⊗[ℤ] X) :
    realExt Q v = realExtBilin Q.polarBilin v v / 2 := by sorry
