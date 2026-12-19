-- Prove2me | Theorems.hex_c0.hex_94.Thm_MultidimBFM_corollary_3_4
-- name    : MultidimBFM.corollary_3_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:24:11.38362+00:00
-- url     : https://prove2.me/theorems/c094eb35-b18c-54d5-84c9-13dea5c092ff
-- title:
--   Corollary 3.4 — Bayesian budget-feasible mechanisms: ratio ≥ n, and Ω(log n) under no-overbidding, w.r.t. OPT_Alg
-- statement:
--   (i) For every $n\ge1$ and $\varepsilon>0$ there are an instance on $n$ items (players, additive $v$, $B>0$) and a prior $D$ on additive cost profiles with $\mathbb E_D[\mathrm{OPT}_{Alg}]>0$ such that every Bayesian budget-feasible mechanism for $D$ has $\mathbb E_D[v(f(c))]\le\frac{1+\varepsilon}{n}\mathbb E_D[\mathrm{OPT}_{Alg}(v,B,c)]$.
--   (ii) There is $C>0$ such that for every $n\ge1$ there are an instance on $n$ items with the no-overbidding additive cost class and such a prior with $\mathbb E_D[v(f(c))]\le C\,\mathbb E_D[\mathrm{OPT}_{Alg}]/(1+\log n)$ for every Bayesian budget-feasible mechanism.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: "no Bayesian BF mechanism can achieve approximation ratio better than n" (ratio α: E_D[v(f(c))] ≥ E_D[OPT_Alg]/α) → for all ε > 0 some instance and prior force E_D[v(f(c))] ≤ ((1+ε)/n) E_D[OPT_Alg]; reason: equivalent: no ratio α < n is achievable, as in Theorem 3.2
--   - encoding: prior D on C → a prior with finite support (weights on Fin m) on additive cost profiles, a valid distribution, E_D[OPT_Alg] > 0; reason: the proof’s priors have finite support; validity and a positive benchmark exclude vacuous witnesses
--   - reading: "the expected payment made by M on any input c ∈ C drawn from D is at most B" → expected payment ≤ B on every input of the support; reason: per-input reading; the proof (via Theorem 3.3(b)’s p₀ ≤ B) uses it per input
--   - encoding: OPT_Alg/O(log n) → ∃ C > 0 before n: value ≤ C · OPT_Alg/(1 + log n); reason: O(·) with an absolute constant; 1 + log n avoids log 1 = 0 at n = 1
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Corollary 3.4, p. 15, PDF 16; §A.1, pp. 42–43, PDF 43–44

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism

namespace MultidimBFM

/-- **Corollary 3.4** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Corollary 3.4, p. 15, PDF 16; proof §A.1, pp. 42–43, PDF 43–44). No
Bayesian budget-feasible mechanism can achieve approximation ratio better than `n`, and better
than `O(log n)` assuming no-overbidding, relative to `OPT_Alg(v, B, c)`.

**Formalization Note.** (i) For every `n ≥ 1` and `ε > 0` there are an instance on `U = Fin n`
(players, additive `v`, `B > 0`) and a prior `D` (finite support, on additive cost profiles, with
`E_D[OPT_Alg] > 0`) such that every Bayesian budget-feasible mechanism for `D` has
`E_D[v(f(c))] ≤ ((1 + ε)/n) E_D[OPT_Alg]`. (ii) There is `Cst > 0` such that for every `n ≥ 1` an
instance with the no-overbidding additive class and a prior give
`E_D[v(f(c))] ≤ Cst · E_D[OPT_Alg]/(1 + log n)` for every Bayesian budget-feasible mechanism.
Approximation ratio `α` means `E_D[v(f(c))] ≥ E_D[OPT_Alg]/α` (§A.1). -/
theorem corollary_3_4 :
    (∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (owner : Fin n → Fin k)
      (v : Finset (Fin n) → ℝ), IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
      ∃ (m : ℕ) (D : Prior n k (Fin m)), IsDistribution D.w ∧
        (∀ j, InClass (additiveCostClass owner) (D.prof j)) ∧
        0 < ∑ j, D.w j * optAlg owner v B (D.prof j) ∧
        ∀ M : LotteryMech n k, M.IsBayesianBF owner (additiveCostClass owner) B D →
          ∑ j, D.w j * M.expValue v (D.prof j) ≤
            (1 + ε) / n * ∑ j, D.w j * optAlg owner v B (D.prof j)) ∧
    (∃ Cst : ℝ, 0 < Cst ∧ ∀ n : ℕ, 0 < n → ∃ (k : ℕ) (owner : Fin n → Fin k)
      (v : Finset (Fin n) → ℝ), IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
      ∃ (m : ℕ) (D : Prior n k (Fin m)), IsDistribution D.w ∧
        (∀ j, InClass (fun i => {c ∈ additiveCostClass owner i | ∀ e, c {e} ≤ B}) (D.prof j)) ∧
        0 < ∑ j, D.w j * optAlg owner v B (D.prof j) ∧
        ∀ M : LotteryMech n k,
          M.IsBayesianBF owner (fun i => {c ∈ additiveCostClass owner i | ∀ e, c {e} ≤ B}) B D →
          ∑ j, D.w j * M.expValue v (D.prof j) ≤
            Cst * (∑ j, D.w j * optAlg owner v B (D.prof j)) / (1 + Real.log n)) := by sorry

end MultidimBFM
