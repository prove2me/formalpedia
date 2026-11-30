-- Prove2me | Theorems.hex_94.hex_d3.Thm_iSup_nonzero_of_nonzero
-- name    : iSup_nonzero_of_nonzero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:14:47.88104+00:00
-- url     : https://prove2.me/theorems/94d357b3-2f8c-58d5-ad32-2cb9c2bdbb8f
-- title:
--   i Sup nonzero of nonzero: i Sup nonzero of nonzero
-- statement:
--   The i Sup nonzero of nonzero construction uses the i Sup nonzero of nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Basic.lean#L29-L33
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Basic.lean#L29-L33

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
set_option autoImplicit false

theorem iSup_nonzero_of_nonzero {f : ℝ → ENNReal} (hf_nonzero : f ≠ 0) : iSup f ≠ 0 := by sorry
