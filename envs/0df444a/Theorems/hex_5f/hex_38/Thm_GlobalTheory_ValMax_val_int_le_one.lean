-- Prove2me | Theorems.hex_5f.hex_38.Thm_GlobalTheory_ValMax_val_int_le_one
-- name    : GlobalTheory.ValMax.val_int_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:12:46.733212+00:00
-- url     : https://prove2.me/theorems/5f38f813-2e4c-4977-a105-f7b44c63f0cb
-- title:
--   Val Max: val int le one
-- statement:
--   The Val Max construction uses the val int le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatDegreeMinpolyLe.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatDegreeMinpolyLe.lean#L10-L11

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_b4.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatDegreeMinpolyLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.ValMax
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.ValMax.val_int_le_one (V : ValuationSubring Ω) (z : ℤ) : V.valuation (z : Ω) ≤ 1 := by sorry
