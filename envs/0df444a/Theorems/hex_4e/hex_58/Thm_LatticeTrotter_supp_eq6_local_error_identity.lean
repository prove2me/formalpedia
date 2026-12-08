-- Prove2me | Theorems.hex_4e.hex_58.Thm_LatticeTrotter_supp_eq6_local_error_identity
-- name    : LatticeTrotter.supp_eq6_local_error_identity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:42.820485+00:00
-- url     : https://prove2.me/theorems/4e581285-324d-53f1-b82e-a7c66499442d
-- title:
--   Supplement Eq. (6): $e^{-itB}e^{-itA}-e^{-it(A+B)}=\int_0^t\!d\tau_1\!\int_0^{\tau_1}\!d\tau_2\,e^{-i(t-\tau_1)(A+B)}e^{-i\tau_1B}e^{i\tau_2B}[-iB,-iA]e^{-i\tau_2B}e^{-i\tau_1A}$
-- statement:
--   For all square complex matrices $A$ (in the role of $H_{\mathrm{odd}}$) and $B$ (in the role of $H_{\mathrm{even}}$) and every real $t$,
--   $$e^{-itB}e^{-itA}-e^{-it(A+B)}=\int_0^td\tau_1\int_0^{\tau_1}d\tau_2\,e^{-i(t-\tau_1)(A+B)}e^{-i\tau_1B}e^{i\tau_2B}\big[-iB,-iA\big]e^{-i\tau_2B}e^{-i\tau_1A}.$$
--   For a lattice Hamiltonian, $A=H_{\mathrm{odd}}$, $B=H_{\mathrm{even}}$ and $A+B=H$.
--
--   Differences from the source:
--   - generalization: H_even, H_odd of an n-qubit lattice Hamiltonian, H = H_even + H_odd → arbitrary square complex matrices B, A of any finite dimension, H = A + B; reason: the identity is the variation-of-constants formula and uses no property of the lattice; A = H_odd, B = H_even gives the source
--   - reading: t (no range stated) → every real t; reason: the identity holds for every real t (oriented integrals)
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Supplement Section I, Eq. (6), Supplementary Material p. S1 (PDF 8)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Supplementary Material, Section I, Eq. (6) (arXiv:1901.00564v2, p. S1, PDF 8), with
`A = H_odd`, `B = H_even` (stated for arbitrary square matrices):
`e^{−itB}e^{−itA} − e^{−it(A+B)} = ∫_0^t dτ₁ ∫_0^{τ₁} dτ₂ e^{−i(t−τ₁)(A+B)} e^{−iτ₁B} e^{iτ₂B}
  [−iB, −iA] e^{−iτ₂B} e^{−iτ₁A}`. -/
theorem supp_eq6_local_error_identity {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (t : ℝ) :
    S1 A B t - U (A + B) t =
      ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁,
        U (A + B) (t - τ₁) * U B τ₁ * U B (-τ₂) *
          ad (-(Complex.I) • B) (-(Complex.I) • A) * U B τ₂ * U A τ₁ := by sorry

end LatticeTrotter
