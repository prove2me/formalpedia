-- Prove2me | Theorems.hex_a0.hex_b1.Thm_NUS_Bernoulli_wt_nonneg
-- name    : NUS.Bernoulli.wt_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:01:21.818799+00:00
-- url     : https://prove2.me/theorems/a0b1c76d-d914-4104-95db-f0d1c087204c
-- title:
--   Bernoulli: wt nonneg
-- statement:
--   The Bernoulli construction uses the wt nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L140-L142
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L140-L142

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]

theorem NUS.Bernoulli.wt_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ω : ι → Bool) : 0 ≤ wt θ ω := by sorry
