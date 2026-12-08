-- Prove2me | Theorems.hex_ba.hex_3b.Thm_RedundancyFreeHam_lemma_7
-- name    : RedundancyFreeHam.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:06.12671+00:00
-- url     : https://prove2.me/theorems/ba3b1b12-6741-5cd0-8412-9810418039c0
-- title:
--   Lemma 7: $\|\mathcal P_i^\dagger[\mathcal P_i,h^{fk}_j]\|\le\sum_{\ell>0}n(i,j,\ell)(C\beta)^\ell$
-- statement:
--   Fix the local dimension $D$. There are constants $C,c>0$ such that, for every system as in Lemma 4, every $\beta\ge0$ with $\beta d\le c$ and all sites $i\ne j$,
--
--   $$\bigl\|\mathcal P_i(\beta)^\dagger[\mathcal P_i(\beta),h^{fk}_j(\beta)]\bigr\|\le\sum_{\ell>0}n(i,j,\ell)\,(C\beta)^\ell,$$
--
--   where $n(i,j,\ell)$ is the number of paths of length $\ell$ from $i$ to $j$ in the graph. The commutator is thus of order $\beta^{\operatorname{dist}(i,j)}$, which makes the cross terms of $H_{FK}^2$ summable for small $\beta d$.
--
--   Differences from the source:
--   - reading: ‖𝒫_i†[𝒫_i, h_j]‖ = Σ_{ℓ>0} n(i,j,ℓ) O(β)^ℓ for sufficiently small βd → ≤ Σ_{ℓ>0} n(i,j,ℓ)(Cβ)^ℓ with C and the threshold c depending only on D; reason: the proof derives an upper bound with a uniform constant ('bounded by O(β)^ℓ for sufficiently small dβ')
--   - reading: n(i,j,ℓ) the number of distinct paths from i to j with distance ℓ → the number of paths (no repeated vertex) of length ℓ from i to j; reason: the proof counts minimum-length paths inside a connected multiset, which are such paths
--   - reading: Lemma 7 stated without i ≠ j → i ≠ j; reason: the lemma is used for pairs i ≠ j (p. 24, 'Consider any pair i ≠ j'); at i = j the right side vanishes
--   - encoding: β ≥ 0 implicit → β ≥ 0 stated as a hypothesis; reason: the inverse temperature is nonnegative
--   - reading: a graph of degree at most G; H a sum of edge terms with ‖O_{i,j}‖ ≤ 1 → maximum degree at most d (FKAdmissible); Hermitian terms with ‖O_{i,j}‖ ≤ 1; reason: the printed G is the degree d used in every statement of Section VII; Hamiltonian terms are Hermitian
-- source:
--   arXiv:2610.03697v1, Lemma 7, p. 24 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Lemma 7, p. 24)

import Mathlib
import Definitions.hex_a8.hex_20.Def_RedundancyFreeHam_FeiguinKlich

open Matrix

namespace RedundancyFreeHam

/-- **Lemma 7** (arXiv:2610.03697v1, p. 24). For qudits of dimension `D` there are constants
`C, c > 0` such that, whenever `βd ≤ c`, for all sites `i ≠ j`
`‖𝒫_i(β)†[𝒫_i(β), h^fk_j(β)]‖ ≤ Σ_{ℓ > 0} n(i, j, ℓ) (Cβ)^ℓ`, where `n(i, j, ℓ)` is the number of
paths of length `ℓ` from `i` to `j` in the graph (the printed `O(β)^ℓ`, with one uniform `C`). -/
theorem lemma_7 (D : ℕ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n d : ℕ) (G : SimpleGraph (Fin n))
        (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
        1 ≤ d → FKAdmissible G d O → ∀ β : ℝ, 0 ≤ β → β * d ≤ c →
      ∀ i j : Fin n, i ≠ j →
        opNorm ((fkP G O β i)ᴴ * (fkP G O β i * fkH G O β j - fkH G O β j * fkP G O β i)) ≤
          ∑ ℓ ∈ Finset.Icc 1 n, (pathCount G i j ℓ : ℝ) * (C * β) ^ ℓ := by sorry

end RedundancyFreeHam
