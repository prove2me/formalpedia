-- Prove2me | Theorems.hex_ac.hex_82.Thm_GRHLeanSupport_rational_log_product_formula
-- name    : GRHLeanSupport.rational_log_product_formula
-- status  : Proved
-- author  : @hacv16
-- created : 2026-11-28T20:21:11.354137+00:00
-- url     : https://prove2.me/theorems/ac82d1c6-c66a-5ed1-8d5c-64830e002eaa
-- title:
--   Finite logarithmic product formula for rational numbers
-- statement:
--   Let $q$ be a rational number, written in lowest terms with integer numerator $a$ and positive denominator $b$. Let $M$ be a natural number such that $\max(|a|,b)<M$. For a prime $p$, write $|q|_p$ for its $p$-adic norm. Then
--
--   $$
--   \log|q|+\sum_{\substack{p<M\\p\text{ prime}}}\log|q|_p=0.
--   $$
--
--   This is the finite-cutoff rational product formula used in the compact source's height argument: it cancels the rational norm term at the end of `HeightLe.nonneg`. It gives a concrete finite range of primes rather than an abstract sum over all places. The source's remaining height and GRH proof obligations are separate.
--
--   **Formalization Note.** The exact source statement includes $q=0$: Lean sets the real logarithm of zero and the $p$-adic norm of zero to zero. For negative rational numbers, `Real.log` agrees with the logarithm of the absolute value. No nonzero or positivity hypothesis on $q$ is added. This is a faithful port of an existing source lemma, under a separate support namespace to avoid collisions with the ongoing `GRHLean` module port.
-- source:
--   https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean#L24-L30 — log_product_formula; used in HeightLe.nonneg. Apache-2.0.

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open Real Finset
set_option autoImplicit false

theorem GRHLeanSupport.rational_log_product_formula {M : ℕ} {q : ℚ} (h : q.num.natAbs ⊔ q.den < M) :
    Real.log (q : ℝ) + ∑ p ∈ Finset.range M with p.Prime, Real.log (padicNorm p q) = 0 := by
  sorry
