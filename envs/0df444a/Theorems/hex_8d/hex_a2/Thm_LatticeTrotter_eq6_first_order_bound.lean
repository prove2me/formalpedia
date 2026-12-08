-- Prove2me | Theorems.hex_8d.hex_a2.Thm_LatticeTrotter_eq6_first_order_bound
-- name    : LatticeTrotter.eq6_first_order_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:42.596002+00:00
-- url     : https://prove2.me/theorems/8da261e2-cfaa-565f-bdc1-5ff5140a733d
-- title:
--   Eq. (6): $\|e^{-itH_{\mathrm{even}}}e^{-itH_{\mathrm{odd}}}-e^{-itH}\|\le\int_0^t\!d\tau_1\!\int_0^{\tau_1}\!d\tau_2\,\|[H_{\mathrm{even}},H_{\mathrm{odd}}]\|$
-- statement:
--   For Hermitian matrices $A$ (in the role of $H_{\mathrm{odd}}$) and $B$ (in the role of $H_{\mathrm{even}}$) and every $t\ge0$, in the spectral norm,
--   $$\big\|\mathscr S_1(t)-e^{-it(A+B)}\big\|=\big\|e^{-itB}e^{-itA}-e^{-it(A+B)}\big\|\le\int_0^td\tau_1\int_0^{\tau_1}d\tau_2\,\big\|[B,A]\big\|.$$
--
--   Differences from the source:
--   - generalization: H_even, H_odd of an n-qubit lattice Hamiltonian → arbitrary Hermitian matrices B, A of any finite dimension, H = A + B; reason: the derivation (4)-(6) uses only Hermiticity (unitarity of the exponentials); A = H_odd, B = H_even gives the source
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Eq. (6) (first-order error bound), p. 3

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Eq. (6) (arXiv:1901.00564v2, p. 3), with `A = H_odd`, `B = H_even` (stated for arbitrary
Hermitian matrices): for `t ≥ 0`,
`‖e^{−itB}e^{−itA} − e^{−it(A+B)}‖ ≤ ∫_0^t dτ₁ ∫_0^{τ₁} dτ₂ ‖[B, A]‖` (spectral norm). -/
theorem eq6_first_order_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) (ht : 0 ≤ t) :
    ‖S1 A B t - U (A + B) t‖ ≤ ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, ‖ad B A‖ := by sorry

end LatticeTrotter
