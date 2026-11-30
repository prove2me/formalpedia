-- Prove2me | Theorems.hex_80.hex_3f.Thm_NUS_Bernoulli_wt_pos
-- name    : NUS.Bernoulli.wt_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:36:12.484483+00:00
-- url     : https://prove2.me/theorems/803f5a39-3e0f-4cc6-beb2-84be8d05dda5
-- title:
--   Bernoulli: wt pos
-- statement:
--   The Bernoulli construction uses the wt pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L155-L157
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L155-L157

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]

theorem NUS.Bernoulli.wt_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ω : ι → Bool) : 0 < wt θ ω := by sorry
