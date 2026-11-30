-- Prove2me | Theorems.hex_b9.hex_45.Thm_NUS_Bernoulli_efron_stein_of_equiv
-- name    : NUS.Bernoulli.efron_stein_of_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:51:05.560093+00:00
-- url     : https://prove2.me/theorems/b945c71f-f9e7-4443-920a-b59c8e37987f
-- title:
--   Bernoulli: efron stein of equiv
-- statement:
--   Efron–Stein is invariant under a relabelling of the coordinate type.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L558-L572
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L558-L572

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.efron_stein_of_equiv {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (θ : ℝ)
    (h : ∀ G : (b → Bool) → ℝ,
      var θ G ≤ expect θ fun w => ∑ u, (G w - G (Function.update w u false)) ^ 2)
    (F : (a → Bool) → ℝ) :
    var θ F ≤ expect θ fun w => ∑ t, (F w - F (Function.update w t false)) ^ 2 := by sorry
