-- Prove2me | Theorems.hex_6d.hex_b2.Thm_NUS_key_inequality_proof
-- name    : NUS.key_inequality_proof
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:28:46.593069+00:00
-- url     : https://prove2.me/theorems/6db2c8a5-c864-5674-bcd2-48f18f7b7e36
-- title:
--   NUS: key inequality proof
-- statement:
--   The NUS construction uses the key inequality proof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L461-L588
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L461-L588

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.key_inequality_proof :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p n : ℕ) (_ : Fact p.Prime) (S : MinimalNUS p n) (_ : S.Pairing),
        64 ≤ p →
        Real.log p ≤ C * (Real.sqrt n + n / Real.log p) * Real.log n := by sorry
