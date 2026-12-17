-- Prove2me | Theorems.hex_a8.hex_c7.Thm_RandRegSparse_proposition_3_5
-- name    : RandRegSparse.proposition_3_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:37:41.173654+00:00
-- url     : https://prove2.me/theorems/a8c77454-09c3-513f-8006-a823679d439e
-- title:
--   Proposition 3.5 — Bernoulli-type demand: $G(n,n,d)$ serves $(1-\epsilon)n$ with high probability (corrected: $n\ge1$)
-- statement:
--   Fix $p\in(0,1)$, $q=1-p$. There are constants $\epsilon_0,c_1>0$ with the following property. Take any $0<\epsilon<\epsilon_0$, any $\delta\ge c_1\log\log(1/\epsilon)/\log(1/\epsilon)$, any $n\ge1$ and any demand realization $D=\mathbf 1_V/p$ of $\mathcal D_p$ with $|\mathrm{supp}(D)|=|V|=np$. Then a random $G\sim G(n,n,d)$ with integer degree $d\ge(1+\delta)\log(1/\epsilon)/\log(1/q)$ satisfies
--   $$P_G\{z(G,D)\ge(1-\epsilon)n\}>1-c_n(\epsilon),\qquad c_n(\epsilon)=3n\exp(-\delta n\epsilon\log(1/\epsilon)/8).$$
--
--   Differences from the source:
--   - correction: every n (with |supp D| = np) → n ≥ 1; reason: at n = 0, c_n(ε) = 0 and the probability is 1, so the strict inequality reads 1 > 1 and fails; the model has n ≥ 1 nodes (p. 4); excluded case: n = 0 only
--   - encoding: demand realization D ∼ D_p with |supp(D)| = np → D = bernoulliDemand p V = 1_V/p for any V with |V| = np; reason: a realization of D_p is 1/p on its support and 0 elsewhere (p. 11)
--   - encoding: G ∼ G(n,n,d), a multigraph → uniform bijection σ of half-edges Fin n × Fin d; the loss is taken on its support σ.Adj; reason: the LP (2.1) depends only on which pairs are joined (p. 10); same law
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Proposition 3.5, p. 11

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility
import Definitions.hex_a7.hex_e4.Def_RandRegSparse_BipartiteConfig

namespace RandRegSparse

/-- **Proposition 3.5** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse
Network Designs, arXiv:2606.14995v2, Proposition 3.5, p. 11). There are `ε₀, c₁ > 0` such that for
any `0 < ε < ε₀`, any `δ ≥ c₁ log log(1/ε)/log(1/ε)` and any Bernoulli demand realization `D` with
`|supp(D)| = np`, a random `G ∼ G(n, n, d)` with `d ≥ (1 + δ) log(1/ε)/log(1/q)` satisfies
`P_G{z(G, D) ≥ (1 − ε)n} > 1 − c_n(ε)`, `c_n(ε) = 3n exp(−δnε log(1/ε)/8)`.

**Formalization Note.** The realization is `D = 1_V / p` with `V = supp(D)` and `|V| = np`
(`bernoulliDemand p V`); only the graph is random. `ε₀, c₁` depend only on `p`. `δ` and `d` have
no upper bound, as printed (the proof on p. 33 assumes `δ ≤ 1`). `n ≥ 1` (see the item's
differences: at `n = 0` the strict inequality reads `1 > 1`). -/
theorem proposition_3_5 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ δ : ℝ, c₁ * Real.log (Real.log (1 / ε)) / Real.log (1 / ε) ≤ δ →
      ∀ n : ℕ, 1 ≤ n → ∀ V : Finset (Fin n), (V.card : ℝ) = n * p →
      ∀ d : ℕ, (1 + δ) * Real.log (1 / ε) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        1 - 3 * n * Real.exp (-(δ * n * ε * Real.log (1 / ε)) / 8) <
          bcmProb (fun σ : BiConfig n d =>
            (1 - ε) * n ≤ fulfilled σ.Adj (bernoulliDemand p V)) := by sorry

end RandRegSparse
