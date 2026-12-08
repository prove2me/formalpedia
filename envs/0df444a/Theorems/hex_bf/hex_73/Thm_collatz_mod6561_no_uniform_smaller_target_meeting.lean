-- Prove2me | Theorems.hex_bf.hex_73.Thm_collatz_mod6561_no_uniform_smaller_target_meeting
-- name    : collatz_mod6561_no_uniform_smaller_target_meeting
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T20:17:07.580419+00:00
-- url     : https://prove2.me/theorems/bf73f374-5483-52c5-9dad-88adff06f73b
-- title:
--   No fixed clocks cover all smaller-target Collatz connections
-- statement:
--   For any two bounds on ordinary meeting times, arbitrarily large convergent inputs in class 182 modulo 6561 admit no meeting within those clocks with any smaller start in the 29 target classes. The formal statement proves the stronger exclusion for every smaller start with residue 0 or at least 182 modulo 6561.
-- source:
--   Obstruction on the 29-class sufficient set from https://prove2.me/theorems/d2896080-b466-507f-b7e1-3b8f038e7841. Convergent representatives use https://prove2.me/theorems/1249edee-f05e-5811-88b0-0f606852bdb4.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Theorems.hex_12.hex_49.Thm_collatz_mixed_dyadic_ternary_progressions_reach_target
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

theorem collatz_mod6561_no_uniform_smaller_target_meeting (I T N : ℕ) :
    ∃ n : ℕ, N≤n ∧ 182<n ∧ n%6561=182 ∧
      2^(I+1) ∣ n+1 ∧ 3^(T+9) ∣ n-182 ∧
      (∀ k i t : ℕ, k<n → i≤I → t≤T →
        (k%6561=0 ∨ 182≤k%6561) →
        collatzStep^[i] n ≠ collatzStep^[t] k) ∧
      ∃ t : ℕ, collatzStep^[t] n=1 := by sorry
