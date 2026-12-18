-- Prove2me | Theorems.hex_a3.hex_1f.Thm_FTInterfacesQLDPC_lemma_18
-- name    : FTInterfacesQLDPC.lemma_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:09.881562+00:00
-- url     : https://prove2.me/theorems/a31f4205-8b39-5ad0-84ac-5799f0e6149c
-- title:
--   Lemma 18 — local stochastic noise has low weight with high probability
-- statement:
--   Let $0<\mu<1$ and $\delta<2^{-h_2(\mu)/\mu}$, where $h_2$ is the binary entropy. Let $B_1,\dots,B_h$ ($h\ge1$) be qubit systems of $n_1,\dots,n_h$ qubits, $R$ a reference, and let $\mathcal W[B_1,\dots,B_h,R]$ be local stochastic with parameter $\delta$ with respect to each $B_i$. Then
--   $$\mathcal W=(1-\tau)\,\mathcal N+\tau\,\mathcal Z,\qquad \tau\le h\left(2^{h_2(\mu)/\mu}\,\delta\right)^{\mu n},\quad n=\min_i n_i,$$
--   where $\mathcal N$ is a channel of weight at most $\mu n_i$ with respect to every $B_i$, $\mathcal Z$ is a channel and $0\le\tau\le1$.
--
--   In particular, for fixed $h$, the probability that $\mathcal W$ acts non-trivially on more than $\mu n_i$ qubits of some $B_i$ tends to $0$ as $n\to\infty$: for every $\varepsilon>0$ there is $n_0$ such that whenever all $n_i\ge n_0$, every local stochastic decomposition of $\mathcal W$ gives probability at most $\varepsilon$ to such sets.
--
--   This lets local stochastic noise be treated as low-weight noise, which is what error correction controls.
--
--   Differences from the source:
--   - encoding: τ an error probability → 0 ≤ τ ≤ 1; reason: τ weighs a convex mixture of channels
--   - reading: the probability that W acts non-trivially on more than μn_i qubits of some B_i goes to zero as n → ∞ → for fixed h: ∀ ε > 0 ∃ n₀, if all n_i ≥ n₀ then every local stochastic decomposition (Pr_W, N_A) of W gives total weight ≤ ε to the sets A with |A ∩ B_i| > μ n_i for some i; reason: the decomposition of W is not unique; the claim holds for each of them
--   - encoding: i ∈ [h], n = min n_i → h ≥ 1 and n = inf' of n over Fin h; reason: the minimum over an empty index set is undefined
-- source:
--   arXiv:2602.16948v2, Lemma 18, p. 16

import Mathlib
import Definitions.hex_79.hex_46.Def_FTInterfacesQLDPC_Channels

namespace FTInterfacesQLDPC

/-- Lemma 18 (arXiv:2602.16948v2, p. 16). Let `0 < μ < 1` and `δ < 2^{-h₂(μ)/μ}`. Let `W` be a
local stochastic channel with parameter `δ` with respect to each of the blocks `B_i`
(`n_i` qubits, `i ∈ [h]`) of the register `Σ i, Fin (n i)`, and a reference `R`. Then
`W = (1 - τ) N + τ Z` with `N` a channel of weight at most `μ n_i` with respect to every `B_i`,
`Z` a channel and `τ ≤ h (2^{h₂(μ)/μ} δ)^{μ n}`, `n = min_i n_i`. In particular, for fixed `h`, the
probability (in any local stochastic decomposition of `W`) that `W` acts non-trivially on more
than `μ n_i` qubits of some `B_i` tends to zero as `n → ∞`. -/
theorem lemma_18 (μ δ : ℝ) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ : δ < (2 : ℝ) ^ (-(h2 μ / μ))) :
    (∀ (h : ℕ) (hh : 0 < h) (n : Fin h → ℕ) (R : Type) [Fintype R] [DecidableEq R]
        (W : Chan (Qb (Σ i : Fin h, Fin (n i)) × R) (Qb (Σ i : Fin h, Fin (n i)) × R)),
        IsLocalStochastic (fun q : Σ i : Fin h, Fin (n i) => q.1) (fun _ => δ) W →
        ∃ (τ : ℝ) (N Z : Chan (Qb (Σ i : Fin h, Fin (n i)) × R) (Qb (Σ i : Fin h, Fin (n i)) × R)),
          0 ≤ τ ∧ τ ≤ 1 ∧
          τ ≤ h * ((2 : ℝ) ^ (h2 μ / μ) * δ) ^
            (μ * (Finset.univ.inf' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ n : ℕ)) ∧
          IsChannel N ∧ (∀ i, ChanWeightLE (Finset.univ.filter fun q => q.1 = i) (μ * n i) N) ∧
          IsChannel Z ∧ W = mix τ N Z) ∧
    (∀ (h : ℕ), 0 < h → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : Fin h → ℕ), (∀ i, n₀ ≤ n i) →
        ∀ (R : Type) [Fintype R] [DecidableEq R]
          (W : Chan (Qb (Σ i : Fin h, Fin (n i)) × R) (Qb (Σ i : Fin h, Fin (n i)) × R))
          (P : Finset (Σ i : Fin h, Fin (n i)) → ℝ)
          (N : Finset (Σ i : Fin h, Fin (n i)) →
            Chan (Qb (Σ i : Fin h, Fin (n i)) × R) (Qb (Σ i : Fin h, Fin (n i)) × R)),
          IsLSDecomp (fun q : Σ i : Fin h, Fin (n i) => q.1) (fun _ => δ) W P N →
          ∑ A ∈ Finset.univ.filter
              (fun A : Finset (Σ i : Fin h, Fin (n i)) =>
                ∃ i, μ * n i < ((A.filter fun q => q.1 = i).card : ℝ)), P A ≤ ε) := by sorry

end FTInterfacesQLDPC
