-- Prove2me | Theorems.hex_60.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_BT_OrderApi_mul_mem_prodSpan
-- name    : GlobalTheory.CompanionTheory.Ar.BT.OrderApi.mul_mem_prodSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:40:09.967916+00:00
-- url     : https://prove2.me/theorems/60213706-21f8-4689-9439-82acf5d5bdb5
-- title:
--   Order Api: mul mem prod Span
-- statement:
--   The Order Api construction uses the mul mem prod Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/TranslateMemIndOrder.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/TranslateMemIndOrder.lean#L49-L51

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
open GlobalTheory.CompanionTheory.Ar.BT.OrderApi
omit [CommGroup T]

theorem GlobalTheory.CompanionTheory.Ar.BT.OrderApi.mul_mem_prodSpan {A : Subalgebra R (T → R)} {a b : T → R} (ha : a ∈ A) (hb : b ∈ A) :
    (fun z : T × T => a z.1 * b z.2) ∈ prodSpan A := by sorry
