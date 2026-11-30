-- Prove2me | Theorems.hex_82.hex_f1.Thm_NUS_Bernoulli_expect_mono
-- name    : NUS.Bernoulli.expect_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:02:30.875187+00:00
-- url     : https://prove2.me/theorems/82f16354-d563-5763-91c4-6ecae849dddc
-- title:
--   Bernoulli: expect mono
-- statement:
--   The Bernoulli construction uses the expect mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L214-L216
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L214-L216

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_mono {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {F G : (ι → Bool) → ℝ}
    (h : ∀ ω, F ω ≤ G ω) : expect θ F ≤ expect θ G := by sorry
