-- Prove2me | Theorems.hex_79.hex_fd.Thm_NUS_Bernoulli_markov
-- name    : NUS.Bernoulli.markov
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:40:18.081879+00:00
-- url     : https://prove2.me/theorems/79fdb586-8d68-4aea-a033-92d140485b0f
-- title:
--   Bernoulli: markov
-- statement:
--   Markov's inequality for the product Bernoulli measure.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L274-L288
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L274-L288

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.markov {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (F : (ι → Bool) → ℝ)
    (hF : ∀ ω, 0 ≤ F ω) {a : ℝ} (ha : 0 < a) :
    expect θ (fun ω => if a ≤ F ω then (1 : ℝ) else 0) ≤ expect θ F / a := by sorry
