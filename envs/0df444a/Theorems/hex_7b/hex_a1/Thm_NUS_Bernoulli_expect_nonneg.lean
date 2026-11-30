-- Prove2me | Theorems.hex_7b.hex_a1.Thm_NUS_Bernoulli_expect_nonneg
-- name    : NUS.Bernoulli.expect_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:38:50.237516+00:00
-- url     : https://prove2.me/theorems/7ba1031c-149a-41aa-a7d3-9fedecb881ff
-- title:
--   Bernoulli: expect nonneg
-- statement:
--   The Bernoulli construction uses the expect nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L210-L212
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L210-L212

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {F : (ι → Bool) → ℝ}
    (hF : ∀ ω, 0 ≤ F ω) : 0 ≤ expect θ F := by sorry
