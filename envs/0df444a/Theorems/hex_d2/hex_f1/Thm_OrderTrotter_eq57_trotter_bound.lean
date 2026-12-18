-- Prove2me | Theorems.hex_d2.hex_f1.Thm_OrderTrotter_eq57_trotter_bound
-- name    : OrderTrotter.eq57_trotter_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:40.670418+00:00
-- url     : https://prove2.me/theorems/d2f126c0-5390-58dc-a043-42ccac3bd65f
-- title:
--   Full Trotter error bound, Eq. (57): $\|\mathcal A_{c,n}\|\le\|\mathcal A_{c,L}\|+\sum_{k=L+1}^n(\|C^{[L]}_k-F^{[L]}_k\|+\beta^{[L]}_{F,k}+\beta^{[L]}_{C,k})$
-- statement:
--   For the chain with Hermitian local terms, any product formula $S$ (gate list with real coefficients), $\tau\ge0$ and $1\le L\le n$:
--   $$\|\mathcal A_{c,n}\|\le\|\mathcal A_{c,L}\|+\sum_{k=L+1}^n\big(\|C^{[L]}_k-F^{[L]}_k\|+\beta^{[L]}_{F,k}+\beta^{[L]}_{C,k}\big),$$
--   where $\mathcal A_{c,k}=U_k-S_k$ ($\mathcal A_{c,n}=e^{-iH\tau}-S(\tau)$), $F^{[L]}_k$ is Eq. (35), $C^{[L]}_k$ is $S_{k-1}^\dagger S_k$ with every gate of label $\le k-L$ deleted, and $\beta^{[L]}_{F,k}$, $\beta^{[L]}_{C,k}$ are the right-hand sides of Eqs. (47) and (56).
--
--   Differences from the source:
--   - generalization: translation-invariant H (H_j = I^{⊗(j−1)} ⊗ h ⊗ I^{⊗(n−j)}, Section II B / Definition 4) → arbitrary Hermitian 2-qubit local terms h_1, …, h_n; reason: the argument uses only locality; the paper says the bound applies to non-translation-invariant H (p. 10); taking h_j = h gives the source statement
--   - generalization: the product formula S^(p)_c (Suzuki, permuted) → an arbitrary gate list (j_ℓ, α_ℓ) with real α_ℓ, S(τ) = ∏_ℓ e^{−iα_ℓτH_{j_ℓ}} in forward order (a label outside 1..n gives an identity gate); reason: Section IV states that the analysis 'applies to arbitrary product formulas' (p. 8); the Suzuki formulas are gate lists
--   - encoding: Section IV A-C objects → the q = 1 instances of the grouped objects (evolIncSl, circIncSl, betaF, betaC with q = 1); reason: Eqs. (61), (63), (66), (67) at q = 1 are Eqs. (35), (47), (52), (56)
--   - encoding: deleting a gate = replacing it by I (Eqs. (28), (34)) → the gate is removed from the gate list; the other gates keep their order and coefficients; reason: same product
--   - encoding: labels k − L, k − q, k − L + 1 as integers → natural-number arithmetic; reason: the hypotheses give q ≤ L < k, so no truncation occurs
--   - encoding: operators on (ℂ²)^{⊗(n+1)} with the spectral norm ‖·‖ → continuous linear endomorphisms of EuclideanSpace ℂ (Fin (n+1) → Fin 2) with the operator norm; H_j = embedding of h_j on qubits j, j+1; H_j := 0 for labels outside 1..n; reason: the operator norm for the Euclidean norm is the spectral norm; same operators
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Full Trotter error bound, Eq. (57), p. 11

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_c7.hex_4e.Def_OrderTrotter_ProductFormula
import Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments

set_option autoImplicit false

namespace OrderTrotter

/-- Eq. (57) (arXiv:2610.03672v1, p. 11), the full Trotter error bound. For the chain with
Hermitian local terms, an arbitrary product formula `S` (gate list `gs`), `τ ≥ 0` and
`1 ≤ L ≤ n`:
`‖A_{c,n}‖ ≤ ‖A_{c,L}‖ + ∑_{k=L+1}^{n} (‖C^{[L]}_k − F^{[L]}_k‖ + β^{[L]}_{F,k} + β^{[L]}_{C,k})`,
where `A_{c,k} = U_k − S_k` (so `A_{c,n} = e^{−iHτ} − S(τ)`), and `β^{[L]}_{F,k}`, `β^{[L]}_{C,k}`
are the explicit right-hand sides of Eqs. (47) and (56) (the `q = 1` cases of `betaF`, `betaC`). -/
theorem eq57_trotter_bound (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h)
    (gs : GateList) (τ : ℝ) (hτ : 0 ≤ τ) (L : ℕ) (hL : 1 ≤ L) (hLn : L ≤ n) :
    ‖accErr n h gs n τ‖ ≤ ‖accErr n h gs L τ‖ +
      ∑ k ∈ Finset.Ioc L n,
        (‖circIncSl n h gs k 1 L τ - evolIncSl n h k 1 L τ‖ +
          betaF n h k 1 L τ + betaC n h gs k 1 L τ) := by sorry

end OrderTrotter
