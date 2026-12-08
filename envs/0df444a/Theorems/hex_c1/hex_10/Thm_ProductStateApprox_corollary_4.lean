-- Prove2me | Theorems.hex_c1.hex_10.Thm_ProductStateApprox_corollary_4
-- name    : ProductStateApprox.corollary_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:17.704305+00:00
-- url     : https://prove2.me/theorems/c1102ce4-7e6d-5b03-85d5-5a8b44e72e7e
-- title:
--   Corollary 4 — a product state with $\operatorname{tr}(H\phi)\le e_0(H)+12(d^2\ln d/D)^{1/3}$
-- statement:
--   Let $G=(V,E)$ be a $D$-regular graph on $n$ qudits of dimension $d$ and $H=\mathbb E_{(i,j)\in E}H_{i,j}=\frac2{nD}\sum_{(i,j)\in E}H_{i,j}$, where $H_{i,j}$ is a Hermitian operator acting only on the qudits $i,j$ with $\|H_{i,j}\|\le1$ (one term per edge). Then there is a product state $|\phi\rangle=|\phi\rangle^{Q_1}\otimes\dots\otimes|\phi\rangle^{Q_n}$ with
--   $$\operatorname{tr}(H\phi)\le e_0(H)+12\Big(\frac{d^2\ln d}{D}\Big)^{1/3}.$$
--
--   Differences from the source:
--   - reading: 'D-regular graph' → a simple graph on Fin n, every vertex of degree D, with 0 < D; reason: the bound divides by D and the edge average needs an edge; graphs in the paper are simple undirected constraint graphs
--   - reading: H_{i,j} with ‖H_{i,j}‖ ≤ 1 acting on qudits i, j → H_{i,j} Hermitian with operator norm ‖H_{i,j}‖ ≤ 1, embedded as H_{i,j} ⊗ I; reason: Hamiltonian terms are Hermitian (Eq. (1), Section 1.2)
--   - encoding: one term H_{i,j} per edge (i, j) ∈ E → a family h i j used for the edges {i, j} with i < j (the other entries are not used); reason: one term per unordered edge
--   - encoding: n = |V| particles → n = 0 is admitted (the empty graph is D-regular), where the register is one-dimensional and H = 0 (the factor 2/(nD) is 2/0 = 0 in Lean); reason: the inequality is then trivially true; no instance of the source is changed
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Corollary 4, p. 6

import Mathlib
import Definitions.hex_10.hex_c3.Def_ProductStateApprox_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Corollary 4, Eq. (7), p. 6: let `G` be a `D`-regular graph on `n` qudits of dimension `d` and
`H = E_{(i,j)∈E} H_{i,j} = (2/(nD)) Σ_{(i,j)∈E} H_{i,j}`, each `H_{i,j}` a Hermitian operator on
the qudits `i, j` with `‖H_{i,j}‖ ≤ 1` (one term per edge `{i, j}`, `i < j`). Then some product
state `|ϕ⟩ = |ϕ_1⟩ ⊗ ⋯ ⊗ |ϕ_n⟩` has `tr(Hϕ) ≤ e0(H) + 12 (d² ln d / D)^{1/3}`. -/
theorem corollary_4 {n d D : ℕ} (hd : 0 < d) (hD : 0 < D) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree D)
    (h : ∀ i j : Fin n, Matrix ({v // v ∈ ({i, j} : Finset (Fin n))} → Fin d)
      ({v // v ∈ ({i, j} : Finset (Fin n))} → Fin d) ℂ)
    (hh : ∀ i j, G.Adj i j → i < j → IsTwoLocalTerm (h i j)) :
    ∃ φ : Fin n → Fin d → ℂ, (∀ i, IsUnitVec (φ i)) ∧
      energy (regularHamiltonian G D h) (prodVec φ) ≤
        groundEnergy (regularHamiltonian G D h) +
          12 * ((d : ℝ) ^ 2 * Real.log d / D) ^ ((1 : ℝ) / 3) := by sorry

end ProductStateApprox
