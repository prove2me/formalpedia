-- Prove2me | Theorems.hex_50.hex_0a.Thm_BipartiteQS_Classical_theorem_2_24
-- name    : BipartiteQS.Classical.theorem_2_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:36.733101+00:00
-- url     : https://prove2.me/theorems/500aa2d4-9440-5430-853c-35d946875f13
-- title:
--   Theorem 2.24 — rational distributions of a pair X₁X₂ give h^{mλ}_{mµ,mν} ≠ 0; h^λ_{µν} ≠ 0 gives a pair with (µ̄, ν̄, λ̄); closure for irrational distributions
-- statement:
--   Fix the alphabet $\mathcal A=\{1,\dots,d\}$. A pair of random variables $X_1X_2$ on $\mathcal A\times\mathcal A$ is given by its joint distribution $p$; its distributions $(\mu,\nu,\lambda)$ are the nonincreasingly sorted distributions of $X_1$, $X_2$ and $X_1X_2$ ($\lambda$ has $d^2$ entries).
--   1. If $p$ is rational, there is a natural number $m\ge1$ such that $m\mu,m\nu,m\lambda$ are integral and $h^{m\lambda}_{m\mu,m\nu}\ne0$.
--   2. Conversely, if $\mu,\nu$ (at most $d$ rows) and $\lambda$ (at most $d^2$ rows) are partitions of $k\ge1$ with $h^\lambda_{\mu\nu}\neq0$, there is a pair $X_1X_2$ with distributions $(\bar\mu,\bar\nu,\bar\lambda)=(\mu/k,\nu/k,\lambda/k)$.
--   3. (Irrational distributions, by limits.) The set of distribution triples $(\mu,\nu,\lambda)$ of pairs $X_1X_2$ equals the closure of the set of normalized triples $(\mu/k,\nu/k,\lambda/k)$ with $k\ge1$ and $h^\lambda_{\mu\nu}\ne0$.
--
--   Differences from the source:
--   - encoding: a pair of random variables X1X2 → its joint probability mass function on A × A = Fin d × Fin d; reason: the statement depends on the pair only through its joint distribution, and a pair with values in finite sets of sizes d₁, d₂ is the instance d = max(d₁, d₂) with zero-probability letters
--   - reading: distributions (µ, ν, λ) → the nonincreasing rearrangements (zero padded to d and d² entries) of the distributions of X1, X2 and X1X2; reason: frequencies are identified with partitions up to a permutation of the alphabet (2.49), and h^λ_{µν} is indexed by partitions
--   - reading: "a natural number m" with h^{mλ}_{mµ,mν} ≠ 0 → m ≥ 1 with mµ, mν, mλ integral; reason: the proof takes m as the length of a string whose frequency distribution equals the distribution of X1X2, so m ≥ 1 and mλ is a frequency; m = 0 would make the clause trivial (h^0_{0,0} = 1)
--   - encoding: converse for any h^λ_{µν} ≠ 0 → also k = |λ| ≥ 1; reason: µ̄ = µ/k is undefined at k = 0
--   - reading: (µ̄, ν̄, λ̄) → (µ/k, ν/k, λ/k) with k = |λ|; reason: the bar is normalization by the string length, as in |G|/|G_µ| ≈ 2^{kH(µ̄)} on the same page
--   - reading: "The statement extends to irrational distributions by taking the appropriate limits" → the set of distribution triples of pairs equals the closure of the set of normalized triples with h ≠ 0; reason: this states both extended directions (every pair is a limit of normalized nonvanishing triples, and every such limit is the triple of a pair)
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.24, p. 60

import Definitions.hex_3b.hex_cc.Def_BipartiteQS_Classical_HCoeff

set_option autoImplicit false

namespace BipartiteQS.Classical

/-- Theorem 2.24, arXiv:quant-ph/0604183v1, p. 60, all three clauses, for the alphabet
`A = {1, …, d}`:
1. if a pair of random variables `X₁X₂` on `A × A` has rational joint distribution `p`, with
   sorted distributions `(µ, ν, λ)` of `X₁`, `X₂`, `X₁X₂`, then there is a natural number
   `m ≥ 1` such that `mµ, mν, mλ` are integer vectors and `h^{mλ}_{mµ,mν} ≠ 0`;
2. conversely, if `h^λ_{µν} ≠ 0` for partitions `µ, ν` (at most `d` rows) and `λ` (at most `d²`
   rows) of `k ≥ 1`, there is a pair `X₁X₂` with sorted distributions
   `(µ̄, ν̄, λ̄) = (µ/k, ν/k, λ/k)`;
3. (extension to irrational distributions by limits) the set of sorted distribution triples of
   pairs `X₁X₂` is the closure of the set of normalized triples `(µ/k, ν/k, λ/k)` with
   `h^λ_{µν} ≠ 0`. -/
theorem theorem_2_24 (d : ℕ) :
    (∀ p : Fin d × Fin d → ℝ, IsJointPMF p → (∀ a, ∃ q : ℚ, p a = q) →
      ∀ (μ ν : Fin d → ℝ) (lam : Fin (d * d) → ℝ), IsDistributionTriple p μ ν lam →
        ∃ m : ℕ, 0 < m ∧ ∃ (μ' ν' : Fin d → ℕ) (lam' : Fin (d * d) → ℕ),
          (∀ i, (μ' i : ℝ) = m * μ i) ∧ (∀ j, (ν' j : ℝ) = m * ν j) ∧
          (∀ l, (lam' l : ℝ) = m * lam l) ∧ hCoeff lam' μ' ν' ≠ 0) ∧
    (∀ (μ ν : Fin d → ℕ) (lam : Fin (d * d) → ℕ), Antitone μ → Antitone ν → Antitone lam →
      hCoeff lam μ ν ≠ 0 → 0 < ∑ l, lam l →
        ∃ p : Fin d × Fin d → ℝ, IsJointPMF p ∧
          IsDistributionTriple p (fun i => (μ i : ℝ) / ∑ l, (lam l : ℝ))
            (fun j => (ν j : ℝ) / ∑ l, (lam l : ℝ)) (fun l' => (lam l' : ℝ) / ∑ l, (lam l : ℝ))) ∧
    {t : (Fin d → ℝ) × (Fin d → ℝ) × (Fin (d * d) → ℝ) |
        ∃ p : Fin d × Fin d → ℝ, IsJointPMF p ∧ IsDistributionTriple p t.1 t.2.1 t.2.2} =
      closure {t : (Fin d → ℝ) × (Fin d → ℝ) × (Fin (d * d) → ℝ) |
        ∃ (μ ν : Fin d → ℕ) (lam : Fin (d * d) → ℕ), Antitone μ ∧ Antitone ν ∧ Antitone lam ∧
          hCoeff lam μ ν ≠ 0 ∧ 0 < ∑ l, lam l ∧
          t = ((fun i => (μ i : ℝ) / ∑ l, (lam l : ℝ)), (fun j => (ν j : ℝ) / ∑ l, (lam l : ℝ)),
            (fun l' => (lam l' : ℝ) / ∑ l, (lam l : ℝ)))} := by sorry

end BipartiteQS.Classical
