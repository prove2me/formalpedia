-- Prove2me | Theorems.hex_5d.hex_d1.Thm_RedundancyFreeHam_lemma_4
-- name    : RedundancyFreeHam.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:32.566387+00:00
-- url     : https://prove2.me/theorems/5dd1e67d-4cb7-54bd-9433-384e3c6f8636
-- title:
--   Lemma 4: for small $\beta d$, $h^{fk}_i(\beta)$ has the kernel dimension of $P_i$ and nonzero spectrum near 1
-- statement:
--   Fix the local dimension $D$. For every $\varepsilon>0$ there is $c>0$ such that, for every graph of maximum degree at most $d\ge1$, every Hamiltonian $H=\sum_{(i,j)\in E}O_{i,j}$ with Hermitian two-site terms $\|O_{i,j}\|\le1$, every $\beta\ge0$ with $\beta d\le c$ and every site $i$:
--
--   1. $h^{fk}_i(\beta)$ has the same number of zero eigenvalues as $P_i$;
--   2. every nonzero eigenvalue $\lambda$ of $h^{fk}_i(\beta)$ satisfies $|\lambda-1|\le\varepsilon$.
--
--   So for sufficiently small $\beta d$ the nonzero spectrum lies in an interval around 1 whose width tends to zero as $\beta d\to0$.
--
--   Differences from the source:
--   - reading: for sufficiently small βd; an interval around 1 with width tending to zero as βd → 0 → for every ε > 0 a threshold c depending only on D and ε, uniform in the graph, the system size and i, with βd ≤ c giving both clauses; reason: the uniform reading; a threshold depending on the system would make the statement trivial
--   - reading: a graph of degree at most G; H a sum of edge terms → maximum degree at most d; Hermitian terms with ‖O_{i,j}‖ ≤ 1; reason: the printed G is the degree d used in every statement; Hamiltonian terms are Hermitian
--   - encoding: β ≥ 0 implicit → β ≥ 0 stated as a hypothesis; reason: the inverse temperature is nonnegative
-- source:
--   arXiv:2610.03697v1, Lemma 4, p. 23 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Lemma 4, p. 23)

import Mathlib
import Definitions.hex_a8.hex_20.Def_RedundancyFreeHam_FeiguinKlich

namespace RedundancyFreeHam

/-- **Lemma 4** (arXiv:2610.03697v1, p. 23). For qudits of dimension `D` and sufficiently small
`βd` (uniformly in the system), `h^fk_i(β)` has as many zero eigenvalues as `P_i`, and its nonzero
eigenvalues lie within `ε` of `1`, with `ε → 0` as `βd → 0`: for every `ε > 0` there is `c > 0`
such that `βd ≤ c` gives both properties for every system and every site `i`. -/
theorem lemma_4 (D : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ (n d : ℕ) (G : SimpleGraph (Fin n))
        (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
        1 ≤ d → FKAdmissible G d O → ∀ β : ℝ, 0 ≤ β → β * d ≤ c →
      ∀ i : Fin n, kerDim (fkH G O β i) = kerDim (projME (n := n) (D := D) i) ∧
        ∀ μ ∈ spectrum ℂ (fkH G O β i), μ ≠ 0 → ‖μ - 1‖ ≤ ε := by sorry

end RedundancyFreeHam
