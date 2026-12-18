-- Prove2me | Theorems.hex_4f.hex_66.Thm_StationaryBipMatching_indep_chain_test_function
-- name    : StationaryBipMatching.indep_chain_test_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:46:12.933648+00:00
-- url     : https://prove2.me/theorems/4f66c68a-b5e1-5d94-9591-469d9997ad82
-- title:
--   Test functions for independent immigration–death chains
-- statement:
--   Consider $m$ independent immigration–death chains on $\mathbb N$: coordinate $i$ moves up by one at rate $\lambda_i>0$ and, from state $n$, down by one at rate $\kappa_i n$ with $\kappa_i>0$. Its generator acts on $W:\mathbb N^m\to\mathbb R$ by
--   $$
--   (\mathcal G W)(q)=\sum_{i}\Big(\lambda_i\big(W(q+e_i)-W(q)\big)+\kappa_i q_i\big(W(q-e_i)-W(q)\big)\Big),
--   $$
--   and its stationary law is $\pi=\bigotimes_i\mathrm{Pois}(\lambda_i/\kappa_i)$.
--
--   Let $f:\mathbb N^m\to\mathbb R$ be bounded and nondecreasing (for the coordinatewise order). Then for every $\eta>0$ there is a bounded nondecreasing $W$ such that, for every $q\in\mathbb N^m$,
--   $$
--   \mathbb E_{Y\sim\pi}[f(Y)]-\eta-f(q)\le(\mathcal G W)(q).
--   $$
--
--   Such a $W$ (for instance $W=\int_0^S P_s f\,ds$ with $S$ large, where $P_s$ is the transition semigroup) is the test function through which a process whose death rates are dominated by $\kappa_i q_i$ is compared with the independent chains, as in the stochastic-dominance argument of Claim 2.6.
--
--   **Formalization Note** $q-e_i$ uses truncated subtraction; the term is multiplied by $q_i$, so it vanishes at $q_i=0$.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, arXiv:2411.08218v1, Definition 2.5 and Corollary 2.7 (p. 7), Appendix C (stochastic dominance, p. 30); the transition law of an immigration-death chain is the binomial-Poisson law.

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StationaryBipMatching

/-- A test function for the independent immigration–death chains: if each coordinate `i` of
`ℕ^m` moves up at rate `λ_i > 0` and, from `n`, down at rate `κ_i n` (`κ_i > 0`), then for every
bounded nondecreasing `f` and every `η > 0` there is a bounded nondecreasing `W` with
`G W ≥ π(f) − η − f` pointwise, where `G` is the generator and `π = ⊗_i Pois(λ_i/κ_i)`. -/
theorem indep_chain_test_function {m : ℕ} (lam kap : Fin m → ℝ) (hl : ∀ i, 0 < lam i)
    (hk : ∀ i, 0 < kap i) (f : (Fin m → ℕ) → ℝ) (B : ℝ) (hB : ∀ q, |f q| ≤ B) (hf : Monotone f)
    (η : ℝ) (hη : 0 < η) :
    ∃ (W : (Fin m → ℕ) → ℝ) (C : ℝ), Monotone W ∧ (∀ q, |W q| ≤ C) ∧
      ∀ q, (∑' y : Fin m → ℕ, (∏ i, (poissonMeasure (lam i / kap i).toNNReal).real {y i}) * f y)
          - η - f q ≤
        ∑ i, (lam i * (W (Function.update q i (q i + 1)) - W q) +
          kap i * (q i : ℝ) * (W (Function.update q i (q i - 1)) - W q)) := by sorry

end StationaryBipMatching
