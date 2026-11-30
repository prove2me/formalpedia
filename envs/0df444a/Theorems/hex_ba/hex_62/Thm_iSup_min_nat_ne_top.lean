-- Prove2me | Theorems.hex_ba.hex_62.Thm_iSup_min_nat_ne_top
-- name    : iSup_min_nat_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:14:50.154035+00:00
-- url     : https://prove2.me/theorems/ba6205a5-9f51-4ab6-b5e6-4b1e1a864032
-- title:
--   i Sup min nat ne top: i Sup min nat ne top
-- statement:
--   The i Sup min nat ne top construction uses the i Sup min nat ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Basic.lean#L41-L46
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Basic.lean#L41-L46

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
set_option autoImplicit false

theorem iSup_min_nat_ne_top {ι : Sort*} (n : ℕ) (f : ι → ENNReal) :
    iSup (fun x ↦ min (f x) n) ≠ ⊤ := by sorry
