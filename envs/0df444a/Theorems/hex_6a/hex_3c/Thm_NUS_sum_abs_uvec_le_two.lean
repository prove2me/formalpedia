-- Prove2me | Theorems.hex_6a.hex_3c.Thm_NUS_sum_abs_uvec_le_two
-- name    : NUS.sum_abs_uvec_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:28:29.306052+00:00
-- url     : https://prove2.me/theorems/6a3c4d5c-d438-5793-bec2-38ea9e4c2042
-- title:
--   NUS: sum abs uvec le two
-- statement:
--   The NUS construction uses the sum abs uvec le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L386-L409
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L386-L409

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.sum_abs_uvec_le_two {n : ℕ} (t : Sym2 (Fin n)) :
    ∑ i, |uvec t i| ≤ 2 := by sorry
