-- Prove2me | Theorems.hex_72.hex_34.Thm_collatz_27_convergent_starts_avoid_bounded_clocks_and_all_fixed_affine_cutoffs
-- name    : collatz_27_convergent_starts_avoid_bounded_clocks_and_all_fixed_affine_cutoffs
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:34:37.781486+00:00
-- url     : https://prove2.me/theorems/72347b17-fd2a-5847-8e13-5a88e0df5e56
-- title:
--   Convergent 27 modulo 32 starts can evade every prescribed finite clock and precision bound
-- statement:
--   Given a lower cutoff, a pair of forward and backward meeting clocks, and a precision cutoff $P$, choose a positive start in the early $27\bmod32$ residual beyond the lower cutoff. Its first 128 ordinary iterates meet the depth-16 preimage filter, and it obeys the listed residue exclusions.
--
--   No smaller start has a common orbit point within the two specified clocks, and every uniform affine test at a precision at most $P$ rejects it. Nevertheless this particular start eventually reaches $1$.
-- source:
--   Strengthens the bounded-clock theorem https://prove2.me/theorems/0981730c-f9ed-5fdd-92dd-1c33acfcccbb. Uses the parametric affine rejection https://prove2.me/theorems/69a5da8e-25ae-580d-a184-c1375d73c9a2 and the mixed-congruence reachability theorem https://prove2.me/theorems/1249edee-f05e-5811-88b0-0f606852bdb4.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Mathlib.Logic.Function.Iterate

theorem collatz_27_convergent_starts_avoid_bounded_clocks_and_all_fixed_affine_cutoffs (I T P N : ℕ) :
    ∃ n : ℕ, N≤n ∧ 2310000≤n ∧ n%32=27 ∧
      (n%9=0 ∨ n%9=1 ∨ n%9=3 ∨ n%9=6 ∨ n%9=7) ∧
      (∀ t : ℕ, t≤128 → n≤collatzMinPreimage 16 (collatzStep^[t] n)) ∧
      n%81≠10 ∧ n%9216≠1563 ∧
      (∀ k a b : ℕ, k<n → a≤I → b≤T → collatzStep^[a] n≠collatzStep^[b] k) ∧
      (∀ K ≤ P, syracuseAffineCertificate K (n%2^K) = false) ∧
      ∃ t : ℕ, collatzStep^[t] n = 1 := by sorry
