-- Prove2me | Theorems.hex_bd.hex_c2.Thm_OrderTrotter_eq56_circuit_tail
-- name    : OrderTrotter.eq56_circuit_tail
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:35.05147+00:00
-- url     : https://prove2.me/theorems/bdc2bfd9-5e0c-5cfa-badc-3454c00f2572
-- title:
--   Circuit-tail bound, Eq. (56): $\|C_k-C^{[L]}_k\|\le\sum_{j_\ell=k-L}\|[W^{[L]}_{\ell-1},G_\ell]\|$
-- statement:
--   For the chain with Hermitian local terms, any product formula $S$ (gate list $(j_\ell,\alpha_\ell)$, real $\alpha_\ell$), $1\le L$, $L+1\le k\le n$ and every $\tau$: write $S_k=G_1\cdots G_{M_k}$ (the gates of label $\le k$ in order, $G_\ell=e^{-i\alpha_\ell\tau H_{j_\ell}}$) and let $W^{[L]}_\ell$ follow the sliced recursion (52) from $W^{[L]}_0=I$ ($W^{[L]}_{\ell-1}G_\ell$ if $j_\ell=k$, $G_\ell^\dagger W^{[L]}_{\ell-1}G_\ell$ if $k-L<j_\ell<k$, unchanged if $j_\ell\le k-L$). Then $W^{[L]}_{M_k}=C^{[L]}_k$ and
--   $$\|C_k-C^{[L]}_k\|\le\sum_{1\le\ell\le M_k,\ j_\ell=k-L}\big\|[W^{[L]}_{\ell-1},G_\ell]\big\|=:\beta^{[L]}_{C,k},$$
--   where $C_k=S_{k-1}^\dagger S_k$ and $C^{[L]}_k$ is the gate product $C_k$ with every gate of label $\le k-L$ deleted.
--
--   Differences from the source:
--   - generalization: translation-invariant H (H_j = I^{⊗(j−1)} ⊗ h ⊗ I^{⊗(n−j)}, Section II B / Definition 4) → arbitrary Hermitian 2-qubit local terms h_1, …, h_n; reason: the argument uses only locality; the paper says the bound applies to non-translation-invariant H (p. 10); taking h_j = h gives the source statement
--   - generalization: the product formula S^(p)_c (Suzuki, permuted) → an arbitrary gate list (j_ℓ, α_ℓ) with real α_ℓ, S(τ) = ∏_ℓ e^{−iα_ℓτH_{j_ℓ}} in forward order (a label outside 1..n gives an identity gate); reason: Section IV states that the analysis 'applies to arbitrary product formulas' (p. 8); the Suzuki formulas are gate lists
--   - generalization: τ > 0 (Definitions 5-6) / τ ≥ 0 → every real τ; reason: the identity holds for every real τ; restricting to τ ≥ 0 gives the source statement
--   - reading: Eq. (56), with 'W^{[L]}_{M_k} = C^{[L]}_k' stated beside the recursion (p. 11) → the item asserts both the identity W^{[L]}_{M_k} = C^{[L]}_k and the bound; reason: the identity is the paper's own claim linking the recursion to C^{[L]}_k
--   - encoding: Section IV C objects (C_k, C^{[L]}_k, W^{[L]}_ℓ) → the q = 1 instances of the grouped objects (circInc, circIncSl, Wsl, betaC with q = 1); reason: Eq. (66) at q = 1 is Eq. (52); same objects
--   - encoding: deleting a gate = replacing it by I (Eqs. (28), (34)) → the gate is removed from the gate list; the other gates keep their order and coefficients; reason: same product
--   - encoding: labels k − L, k − q, k − L + 1 as integers → natural-number arithmetic; reason: the hypotheses give q ≤ L < k, so no truncation occurs
--   - encoding: operators on (ℂ²)^{⊗(n+1)} with the spectral norm ‖·‖ → continuous linear endomorphisms of EuclideanSpace ℂ (Fin (n+1) → Fin 2) with the operator norm; H_j = embedding of h_j on qubits j, j+1; H_j := 0 for labels outside 1..n; reason: the operator norm for the Euclidean norm is the spectral norm; same operators
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Circuit-tail bound, Eq. (56), p. 11

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_c7.hex_4e.Def_OrderTrotter_ProductFormula
import Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments

set_option autoImplicit false

namespace OrderTrotter

/-- Eq. (56) (arXiv:2610.03672v1, p. 11). For the chain with Hermitian local terms, an arbitrary
product formula (gate list `gs`), `1 ≤ L`, `L + 1 ≤ k ≤ n` and every `τ`: writing
`S_k = G_1 ⋯ G_{M_k}` and `W^{[L]}_ℓ` for the sliced recursion (52) (the `q = 1` case of (66)),
`W^{[L]}_{M_k} = C^{[L]}_k` and
`‖C_k − C^{[L]}_k‖ ≤ ∑_{1 ≤ ℓ ≤ M_k, j_ℓ = k−L} ‖[W^{[L]}_{ℓ−1}, G_ℓ]‖ = β^{[L]}_{C,k}`, where
`C_k = S_{k−1}† S_k` and `C^{[L]}_k` is `C_k` with every gate of label `≤ k − L` deleted. -/
theorem eq56_circuit_tail (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h)
    (gs : GateList) (L k : ℕ) (hL : 1 ≤ L) (hLk : L + 1 ≤ k) (hkn : k ≤ n) (τ : ℝ) :
    Wsl n h gs k 1 L τ (gatesUpTo gs k).length = circIncSl n h gs k 1 L τ ∧
    ‖circInc n h gs k 1 τ - circIncSl n h gs k 1 L τ‖ ≤ betaC n h gs k 1 L τ := by sorry

end OrderTrotter
