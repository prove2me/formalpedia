-- Prove2me | Theorems.hex_d9.hex_68.Thm_GlobalTheory_PowCancel_card_linMap_pow
-- name    : GlobalTheory.PowCancel.card_linMap_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:22:34.854671+00:00
-- url     : https://prove2.me/theorems/d96892bf-31f0-543f-95bb-84bece337aec
-- title:
--   Pow Cancel: card lin Map pow
-- statement:
--   The Pow Cancel construction uses the card lin Map pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLinearEquivOfPiFinPowFinite.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLinearEquivOfPiFinPowFinite.lean#L17-L20

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_39.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyEquivOfCardHomStatement
import Definitions.hex_fd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFinite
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
open GlobalTheory GlobalTheory.PowCancel

theorem GlobalTheory.PowCancel.card_linMap_pow (R : Type) [Ring R] (X M : Type) [AddCommGroup X] [Module R X]
    [AddCommGroup M] [Module R M] (l : ℕ) :
    Nat.card (X →ₗ[R] (Fin l → M)) = Nat.card (X →ₗ[R] M) ^ l := by sorry
