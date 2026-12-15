-- Prove2me | Theorems.hex_aa.hex_a3.Thm_PosSemidefForm_cauchy_schwarz
-- name    : PosSemidefForm.cauchy_schwarz
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:33:03.592686+00:00
-- url     : https://prove2.me/theorems/aaa34217-80f7-599d-aa73-1914493cfaff
-- title:
--   Cauchy-Schwarz for the form of a positive semidefinite matrix
-- statement:
--   **Cauchy–Schwarz for the sesquilinear form of a positive semidefinite matrix.** If $M \succeq 0$
--   then for all vectors $v, w$,
--
--   $$\left| v^{\dagger} M w \right|^2 \;\le\; \left(v^{\dagger} M v\right)\left(w^{\dagger} M w\right).$$
--
--   A positive semidefinite matrix defines a semi-inner product $\langle v, w\rangle_M = v^{\dagger}Mw$,
--   and this is its Cauchy–Schwarz inequality. Taking $v, w$ to be basis vectors recovers the entrywise
--   bound $|M_{ij}|^2 \le M_{ii}M_{jj}$; taking general vectors is what allows a state to be split into
--   two pieces — a projection and its complement — with the cross term controlled by the two diagonal
--   terms.
--
--   **Formalization Note** The quadratic form is written `star v ⬝ᵥ (M *ᵥ w)`. Its diagonal values are
--   nonnegative reals for a positive semidefinite matrix, so the right-hand side is stated with
--   `Complex.re`.
-- source:
--   Derived statement, proved here. Cauchy-Schwarz for the semi-inner product of a positive semidefinite matrix, which Mathlib does not have. Generalizes the entrywise bound PosSemidefEntry.norm_sq_le_diag_mul_diag from basis vectors to arbitrary vectors.

import Mathlib

open scoped Matrix ComplexOrder

namespace PosSemidefForm

theorem cauchy_schwarz {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) (v w : ι → ℂ) :
    ‖star v ⬝ᵥ (M *ᵥ w)‖ ^ 2 ≤ (star v ⬝ᵥ (M *ᵥ v)).re * (star w ⬝ᵥ (M *ᵥ w)).re := by sorry

end PosSemidefForm
