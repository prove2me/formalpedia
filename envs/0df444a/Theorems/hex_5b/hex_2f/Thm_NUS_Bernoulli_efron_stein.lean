-- Prove2me | Theorems.hex_5b.hex_2f.Thm_NUS_Bernoulli_efron_stein
-- name    : NUS.Bernoulli.efron_stein
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:50:58.718818+00:00
-- url     : https://prove2.me/theorems/5b2f5580-8afa-4ba1-a12a-d10f3aef4c4b
-- title:
--   Bernoulli: efron stein
-- statement:
--   **The Efron–Stein inequality** for product Bernoulli measures, in the
--   "conditional-variance / switch-off" form used in the proof of Lemma 3.1: writing
--   `Z^{(t,0)}` for the value of `Z` after forcing coordinate `t` off,
--
--   `Var(Z) ≤ E [ ∑ t (Z − Z^{(t,0)})² ]`.
--
--   This follows from the classical Efron–Stein inequality
--   `Var(Z) ≤ ½ ∑ t E[(Z − Z⁽ᵗ⁾)²]` (independent resampling of coordinate `t`), since for
--   a Bernoulli(θ) coordinate `½ E[(Z − Z⁽ᵗ⁾)²] = θ(1−θ)·E[(Z_on − Z_off)²]` while
--   `E[(Z − Z^{(t,0)})²] = θ·E[(Z_on − Z_off)²]`.  This is the single analytic input of
--   Section 3.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L591-L626
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L591-L626

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.efron_stein (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (F : (ι → Bool) → ℝ) :
    var θ F ≤ expect θ fun ω => ∑ t, (F ω - F (Function.update ω t false)) ^ 2 := by sorry
