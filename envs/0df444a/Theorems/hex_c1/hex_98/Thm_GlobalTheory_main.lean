-- Prove2me | Theorems.hex_c1.hex_98.Thm_GlobalTheory_main
-- name    : GlobalTheory.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:37.22983+00:00
-- url     : https://prove2.me/theorems/c1987d19-f4ef-4e1c-9a89-d2d5a86793e6
-- title:
--   Global Theory: main
-- statement:
--   The Global Theory construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSpanPowLeMulLength.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSpanPowLeMulLength.lean#L47-L49

import Mathlib
import Definitions.hex_6f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSpanPowLeMulLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
open GlobalTheory

theorem GlobalTheory.main : ∀ (O : Type) [CommRing O] (p : O) (n : ℕ),
    Module.length O (O ⧸ Ideal.span {p ^ n}) ≤ (n : ℕ∞) * Module.length O (O ⧸ Ideal.span {p}) := by sorry
