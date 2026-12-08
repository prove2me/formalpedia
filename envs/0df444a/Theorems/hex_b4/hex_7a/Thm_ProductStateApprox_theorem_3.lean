-- Prove2me | Theorems.hex_b4.hex_7a.Thm_ProductStateApprox_theorem_3
-- name    : ProductStateApprox.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:25.379488+00:00
-- url     : https://prove2.me/theorems/b47a87bd-1aca-535f-bba9-2aa98abc5741
-- title:
--   Theorem 3 (Basic product-state approximation) — globally separable $\sigma$ with error $12(d^2\ln d/D)^{1/3}$
-- statement:
--   Let $G=(V,E)$ be a $D$-regular graph with $n=|V|$ and $\rho^{Q_1\dots Q_n}$ a state of $n$ qudits of dimension $d$. Then there is a globally separable state $\sigma$ with
--   $$\mathop{\mathbb E}_{(i,j)\in E}\|\rho^{Q_iQ_j}-\sigma^{Q_iQ_j}\|_1\le12\Big(\frac{d^2\ln d}{D}\Big)^{1/3}.$$
--
--   Differences from the source:
--   - reading: 'D-regular graph' → a simple graph on Fin n, every vertex of degree D, with 0 < D; reason: the bound divides by D and the edge average needs an edge; graphs in the paper are simple undirected constraint graphs
--   - encoding: E_{(i,j)∈E} ‖ρ^{QiQj} − σ^{QiQj}‖₁, uniform over the edges → edgeAvg: average over the 2|E| oriented edges of the trace distance of the marginals on the set {i, j}; reason: the summand is symmetric in (i, j) and the trace norm is invariant under reordering the two qudits, so both averages are equal
--   - encoding: σ = Σ_z p_z σ_z with σ_z product states → a finite sum over z : Fin r with a probability vector p and (mixed) local states; reason: in finite dimension Carathéodory makes every mixture of product states a finite one; same set of states
--   - reading: 'an n-qudit state' → a state on (ℂ^d)^{⊗n} with d a positive integer; reason: d is not introduced in the statement; Section 1.2 and Corollary 4 fix it as the local dimension
--   - encoding: n = |V| vertices (an average over a nonempty edge set) → n = 0 is admitted (the empty graph is D-regular), where the edge average is 0/0 = 0; reason: the inequality is then trivially true; no instance of the source is changed
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Theorem 3, p. 6

import Mathlib
import Definitions.hex_10.hex_c3.Def_ProductStateApprox_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Theorem 3 (Basic product-state approximation), Eq. (6), p. 6: let `G` be a `D`-regular graph on
`n` vertices. For every `n`-qudit state `ρ` on `(ℂ^d)^{⊗n}` there is a globally separable state `σ`
with `E_{(i,j)∈E} ‖ρ^{Q_iQ_j} − σ^{Q_iQ_j}‖₁ ≤ 12 (d² ln d / D)^{1/3}`. -/
theorem theorem_3 {n d D : ℕ} (hd : 0 < d) (hD : 0 < D) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree D)
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : IsState ρ) :
    ∃ σ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ, IsState σ ∧ IsGloballySeparable σ ∧
      edgeAvg G (fun i j => traceNorm (margS (Q := fun _ : Fin n => Fin d) {i, j} ρ -
          margS (Q := fun _ : Fin n => Fin d) {i, j} σ)) ≤
        12 * ((d : ℝ) ^ 2 * Real.log d / D) ^ ((1 : ℝ) / 3) := by sorry

end ProductStateApprox
