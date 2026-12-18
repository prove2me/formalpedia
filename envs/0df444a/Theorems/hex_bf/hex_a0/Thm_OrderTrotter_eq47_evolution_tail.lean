-- Prove2me | Theorems.hex_bf.hex_a0.Thm_OrderTrotter_eq47_evolution_tail
-- name    : OrderTrotter.eq47_evolution_tail
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:28.736965+00:00
-- url     : https://prove2.me/theorems/bfa0e424-c9ce-52d8-a288-ddb05ee60982
-- title:
--   Evolution-tail bound, Eq. (47): $\|F_k-F^{[L]}_k\|\le\int_0^\tau(\tau-s)\|[H_{k-L},e^{isH_{[k-L+1,k-1]}}H_ke^{-isH_{[k-L+1,k-1]}}]\|ds$
-- statement:
--   For the chain with Hermitian local terms, $1\le L$, $L+1\le k\le n$ and $\tau\ge0$, with $F_k=U_{k-1}^\dagger U_k$ and $F^{[L]}_k=e^{iH_{[k-L+1,k-1]}\tau}e^{-iH_{[k-L+1,k]}\tau}$ (Eq. (35)),
--   $$\|F_k(\tau)-F^{[L]}_k(\tau)\|\le\int_0^\tau(\tau-s)\big\|[H_{k-L},e^{isH_{[k-L+1,k-1]}}H_ke^{-isH_{[k-L+1,k-1]}}]\big\|\,ds=:\beta^{[L]}_{F,k}.$$
--
--   Differences from the source:
--   - generalization: translation-invariant H (H_j = I^{⊗(j−1)} ⊗ h ⊗ I^{⊗(n−j)}, Section II B / Definition 4) → arbitrary Hermitian 2-qubit local terms h_1, …, h_n; reason: the argument uses only locality; the paper says the bound applies to non-translation-invariant H (p. 10); taking h_j = h gives the source statement
--   - reading: β^{[L]}_{F,k} = 0 when k ≤ L → only k ≥ L + 1 is stated; reason: for k ≤ L the paper sets β = 0 by convention (no slicing); the inequality content is for k > L
--   - encoding: labels k − L, k − q, k − L + 1 as integers → natural-number arithmetic; reason: the hypotheses give q ≤ L < k, so no truncation occurs
--   - encoding: operators on (ℂ²)^{⊗(n+1)} with the spectral norm ‖·‖ → continuous linear endomorphisms of EuclideanSpace ℂ (Fin (n+1) → Fin 2) with the operator norm; H_j = embedding of h_j on qubits j, j+1; H_j := 0 for labels outside 1..n; reason: the operator norm for the Euclidean norm is the spectral norm; same operators
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Evolution-tail bound, Eq. (47), p. 10

import Mathlib
import Definitions.hex_d2.hex_91.Def_OrderTrotter_Commutator
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments

set_option autoImplicit false

namespace OrderTrotter

/-- Eq. (47) (arXiv:2610.03672v1, p. 10). For the chain with Hermitian local terms, `1 ≤ L`,
`L + 1 ≤ k ≤ n` and `τ ≥ 0`, with `F_k = U_{k−1}†U_k` and
`F^{[L]}_k = e^{iH_[k−L+1,k−1]τ} e^{−iH_[k−L+1,k]τ}` (Eq. (35)):
`‖F_k(τ) − F^{[L]}_k(τ)‖ ≤ ∫_0^τ (τ − s) ‖[H_{k−L}, e^{isH_[k−L+1,k−1]} H_k e^{−isH_[k−L+1,k−1]}]‖ ds`. -/
theorem eq47_evolution_tail (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (L k : ℕ)
    (hL : 1 ≤ L) (hLk : L + 1 ≤ k) (hkn : k ≤ n) (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖star (U n h (k - 1) τ) * U n h k τ -
        evol (Hsum n h (k - L + 1) (k - 1)) (-τ) * evol (Hsum n h (k - L + 1) k) τ‖ ≤
      ∫ s in (0 : ℝ)..τ, (τ - s) *
        ‖comm (term n h (k - L))
          (evol (Hsum n h (k - L + 1) (k - 1)) (-s) * term n h k *
            evol (Hsum n h (k - L + 1) (k - 1)) s)‖ := by sorry

end OrderTrotter
