-- Prove2me | Theorems.hex_4b.hex_c9.Thm_QIPBridge_hsNormSq_le_one_of_trace_one
-- name    : QIPBridge.hsNormSq_le_one_of_trace_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-08T23:52:24.108343+00:00
-- url     : https://prove2.me/theorems/4bc9e580-682f-5ed5-ba7b-3592bf2026ae
-- title:
--   A density matrix has Hilbert–Schmidt norm at most one: $\sum_{ij}|\rho_{ij}|^2 \le (\operatorname{tr}\rho)^2$
-- statement:
--   Let $\rho$ be a positive semidefinite matrix on a finite index set $d$ with $\operatorname{tr}\rho = 1$. Then
--   $$\sum_{i,j} |\rho_{ij}|^{2} \le 1.$$
--
--   The left-hand side is the squared Hilbert–Schmidt norm of $\rho$. More generally the proof gives $\sum_{i,j}|\rho_{ij}|^{2}\le (\operatorname{tr}\rho)^{2}$ for every positive semidefinite $\rho$, so a state has Hilbert–Schmidt norm at most one, with equality exactly at pure states.
--
--   The argument is elementary and uses no spectral theory: positive semidefiniteness passes to every principal $2\times 2$ submatrix, whose determinant $\rho_{ii}\rho_{jj}-|\rho_{ij}|^{2}$ is therefore nonnegative, so $|\rho_{ij}|^{2}\le \rho_{ii}\rho_{jj}$ entrywise; summing and factoring gives $(\sum_i \rho_{ii})^{2}=(\operatorname{tr}\rho)^{2}$. This is the missing half of the value-from-consistency estimate in quantum-game rounding: combined with Cauchy–Schwarz for the Hilbert–Schmidt inner product it bounds the bias $\operatorname{tr}(\rho A)$ of a state on an operator $A$ by $\|A\|_{\mathrm{hs}}$.
-- source:
--   Standard; the entrywise step uses positivity of principal $2\times 2$ minors. Used as the state bound in Natarajan–Wright, NEEXP is contained in MIP*, arXiv:1904.13056, Fact 4.31, alongside Cauchy–Schwarz for the Hilbert–Schmidt inner product.

import Mathlib

open scoped BigOperators ComplexOrder

theorem QIPBridge.hsNormSq_le_one_of_trace_one {d : Type*} [Fintype d] [DecidableEq d]
    {rho : Matrix d d ℂ} (h : rho.PosSemidef) (htr : rho.trace = 1) :
    ∑ i, ∑ j, ‖rho i j‖ ^ 2 ≤ 1 := by sorry
