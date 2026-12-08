-- Prove2me | Theorems.hex_78.hex_da.Thm_FermiTrotter_proposition_8
-- name    : FermiTrotter.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:39:25.128492+00:00
-- url     : https://prove2.me/theorems/78daefb3-5244-5560-b2cc-c57d2b079c40
-- title:
--   Proposition 8 — seminorm bounds for the six terms of $[T,V]$
-- statement:
--   For $0\le\eta\le n$ and complex $\tau,\nu\in\mathbb C^{n\times n}$, with $\|\tau\|$ the spectral norm and $\|\nu\|_{\max}$ the max-norm:
--   1. $\|\sum_{j,k,m}\tau_{j,k}\nu_{k,m}A_j^\dagger N_mA_k\|_\eta\le\|\tau\|\|\nu\|_{\max}\eta^2$;
--   2. $\|\sum_{j,k}\tau_{j,k}\nu_{k,k}A_j^\dagger A_k\|_\eta\le\|\tau\|\|\nu\|_{\max}\eta$;
--   3. $\|\sum_{j,k,l}\tau_{j,k}\nu_{l,k}A_j^\dagger N_lA_k\|_\eta\le\|\tau\|\|\nu\|_{\max}\eta^2$;
--   4. $\|\sum_{j,k,m}\tau_{j,k}\nu_{j,m}A_j^\dagger N_mA_k\|_\eta\le\|\tau\|\|\nu\|_{\max}\eta^2$;
--   5. $\|\sum_{j,k}\tau_{j,k}\nu_{j,j}A_j^\dagger A_k\|_\eta\le\|\tau\|\|\nu\|_{\max}\eta$;
--   6. $\|\sum_{j,k,l}\tau_{j,k}\nu_{l,j}A_j^\dagger N_lA_k\|_\eta\le\|\tau\|\|\nu\|_{\max}\eta^2$.
--
--   Differences from the source:
--   - generalization: the six bounds for the coefficient matrices τ, ν of an interacting-electronic Hamiltonian (Hermitian) → arbitrary complex τ, ν ∈ ℂ^{n×n}; reason: the statement is algebraic: the proof uses only τ†τ (Hermitian, norm ‖τ‖²) and |ν_{lm}| ≤ ‖ν‖_max; Hermitian τ, ν are a special case
--   - encoding: max over the η-electron manifold (Eq. (33)) → real supremum ⨆ over the unit vectors of the η-electron subspace; reason: bounded and attained on the compact unit sphere when 0 ≤ η ≤ n, so it is the same maximum
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 8 (p. 19)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 8** (fermionic seminorm of the single-layer commutator, p. 19). For
`0 ≤ η ≤ n`, with `‖τ‖` the spectral norm and `‖ν‖_max` the max-norm:
1. `‖Σ_{j,k,m} τ_{j,k}ν_{k,m}A†_jN_mA_k‖_η ≤ ‖τ‖‖ν‖_max η²`;
2. `‖Σ_{j,k} τ_{j,k}ν_{k,k}A†_jA_k‖_η ≤ ‖τ‖‖ν‖_max η`;
3. `‖Σ_{j,k,l} τ_{j,k}ν_{l,k}A†_jN_lA_k‖_η ≤ ‖τ‖‖ν‖_max η²`;
4. `‖Σ_{j,k,m} τ_{j,k}ν_{j,m}A†_jN_mA_k‖_η ≤ ‖τ‖‖ν‖_max η²`;
5. `‖Σ_{j,k} τ_{j,k}ν_{j,j}A†_jA_k‖_η ≤ ‖τ‖‖ν‖_max η`;
6. `‖Σ_{j,k,l} τ_{j,k}ν_{l,j}A†_jN_lA_k‖_η ≤ ‖τ‖‖ν‖_max η²`. -/
theorem proposition_8 (n η : ℕ) (hη : η ≤ n) (τ ν : Matrix (Fin n) (Fin n) ℂ) :
    seminorm η (∑ j, ∑ k, ∑ m, (τ j k * ν k m) • (cre j * num m * ann k)) ≤
        opNorm τ * maxNorm ν * (η : ℝ) ^ 2 ∧
    seminorm η (∑ j, ∑ k, (τ j k * ν k k) • (cre j * ann k)) ≤
        opNorm τ * maxNorm ν * (η : ℝ) ∧
    seminorm η (∑ j, ∑ k, ∑ l, (τ j k * ν l k) • (cre j * num l * ann k)) ≤
        opNorm τ * maxNorm ν * (η : ℝ) ^ 2 ∧
    seminorm η (∑ j, ∑ k, ∑ m, (τ j k * ν j m) • (cre j * num m * ann k)) ≤
        opNorm τ * maxNorm ν * (η : ℝ) ^ 2 ∧
    seminorm η (∑ j, ∑ k, (τ j k * ν j j) • (cre j * ann k)) ≤
        opNorm τ * maxNorm ν * (η : ℝ) ∧
    seminorm η (∑ j, ∑ k, ∑ l, (τ j k * ν l j) • (cre j * num l * ann k)) ≤
        opNorm τ * maxNorm ν * (η : ℝ) ^ 2 := by sorry

end FermiTrotter
