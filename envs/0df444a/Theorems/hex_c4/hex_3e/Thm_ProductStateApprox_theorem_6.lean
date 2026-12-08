-- Prove2me | Theorems.hex_c4.hex_3e.Thm_ProductStateApprox_theorem_6
-- name    : ProductStateApprox.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:33.693303+00:00
-- url     : https://prove2.me/theorems/c43eb634-e66e-5056-a5b9-8504b6ed38e2
-- title:
--   Theorem 6 (Clustered product-state approximation for regular graphs) — block-separable $\sigma$ with error $9(d^2\bar\Phi_G\bar I/(Dm))^{1/6}+\frac1m+\frac mn$
-- statement:
--   Let $G=(V,E)$ be a $D$-regular graph with $n=|V|$, $m$ a positive integer dividing $n$ and $\{V_1,\dots,V_{n/m}\}$ a partition of $V$ into sets of size $m$; $\bar\Phi_G=\mathbb E_{i\in[n/m]}\Phi_G(V_i)$ is the average expansion of the blocks. Let $\rho$ be a state on $(\mathbb C^d)^{\otimes n}$ and $\bar I=\mathbb E_{i\in[n/m]}I(V_i:V_{-i})_\rho$ (nats). Then there is a state $\sigma$ such that
--
--   1. $\sigma$ is separable with respect to the partition $(V_1,\dots,V_{n/m})$: $\sigma=\sum_zp_z\sigma_z^{V_1}\otimes\dots\otimes\sigma_z^{V_{n/m}}$; and
--   2. $$\mathop{\mathbb E}_{(i,j)\in E}\|\rho^{Q_iQ_j}-\sigma^{Q_iQ_j}\|_1\le9\Big(\frac{d^2\bar\Phi_G}{D}\cdot\frac{\bar I}{m}\Big)^{1/6}+\frac1m+\frac mn .$$
--
--   Differences from the source:
--   - reading: 'D-regular graph' → a simple graph on Fin n, every vertex of degree D, with 0 < D; reason: the bound divides by D and the edge average needs an edge; graphs in the paper are simple undirected constraint graphs
--   - encoding: E_{(i,j)∈E} ‖ρ^{QiQj} − σ^{QiQj}‖₁, uniform over the edges → edgeAvg: average over the 2|E| oriented edges of the trace distance of the marginals on the set {i, j}; reason: the summand is symmetric in (i, j) and the trace norm is invariant under reordering the two qudits, so both averages are equal
--   - encoding: σ = Σ_z p_z σ_z with σ_z product states → a finite sum over z : Fin r with a probability vector p and (mixed) local states; reason: in finite dimension Carathéodory makes every mixture of product states a finite one; same set of states
--   - encoding: a partition {V1, …, V_{n/m}} of V into sets of size m → a block map B : Fin n → Fin (n/m) all of whose fibres have m elements; reason: the same partitions, labelled
--   - encoding: n = |V| vertices (an average over a nonempty edge set) → n = 0 is admitted (the empty graph is D-regular), where the edge average is 0/0 = 0 and m/n = 0; reason: the inequality is then trivially true; no instance of the source is changed
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Theorem 6, p. 7

import Mathlib
import Definitions.hex_10.hex_c3.Def_ProductStateApprox_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Theorem 6 (Clustered product-state approximation for regular graphs), Eq. (8), p. 7: let `G` be
a `D`-regular graph on `n` vertices, `m` a positive integer dividing `n`, and `V_b = B⁻¹(b)`
(`b ∈ [n/m]`) a partition into blocks of size `m`. For every state `ρ` on `(ℂ^d)^{⊗n}` there is a
state `σ`, separable with respect to the partition `(V_1, …, V_{n/m})`, with
`E_{(i,j)∈E} ‖ρ^{Q_iQ_j} − σ^{Q_iQ_j}‖₁ ≤ 9 (d² Φ̄_G/D · Ī/m)^{1/6} + 1/m + m/n`,
`Φ̄_G = E_b Φ_G(V_b)` and `Ī = E_b I(V_b : V_{−b})_ρ` (nats). -/
theorem theorem_6 {n d D m : ℕ} (hd : 0 < d) (hD : 0 < D) (hm : 0 < m) (hmn : m ∣ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree D)
    (B : Fin n → Fin (n / m)) (hB : IsBlockPartition B m)
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : IsState ρ) :
    ∃ σ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ, IsState σ ∧ IsBlockSeparable B σ ∧
      edgeAvg G (fun i j => traceNorm (margS (Q := fun _ : Fin n => Fin d) {i, j} ρ -
          margS (Q := fun _ : Fin n => Fin d) {i, j} σ)) ≤
        9 * ((d : ℝ) ^ 2 * avgBlockExpansion G B / D * (avgBlockMI B ρ / m)) ^ ((1 : ℝ) / 6) +
          1 / (m : ℝ) + (m : ℝ) / n := by sorry

end ProductStateApprox
