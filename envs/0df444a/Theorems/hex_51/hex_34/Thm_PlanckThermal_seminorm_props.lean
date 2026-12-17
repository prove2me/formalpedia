-- Prove2me | Theorems.hex_51.hex_34.Thm_PlanckThermal_seminorm_props
-- name    : PlanckThermal.seminorm_props
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:36.712483+00:00
-- url     : https://prove2.me/theorems/51348488-d225-525b-94d5-e692fd67aa73
-- title:
--   The spectral seminorm $\|A\|=\lambda_{\max}-\lambda_{\min}$ is a seminorm vanishing exactly on multiples of $I$
-- statement:
--   Let $\|A\|=\lambda_{\max}(A)-\lambda_{\min}(A)$ be the spectral seminorm of a Hermitian operator on $\mathbb C^d$. For Hermitian $A,B$, every real $\eta$ and every $\beta$:
--
--   1. $\|\eta A\|=|\eta|\,\|A\|$;
--   2. $\|A+B\|\le\|A\|+\|B\|$;
--   3. $\|A\|=0$ if and only if $A=c\,I$ for some real $c$;
--   4. $\omega(\beta,H+\eta I)=\omega(\beta,H)$ for every Hermitian $H$.
--
--   So $\|\cdot\|$ is a norm on Hermitian operators modulo multiples of the identity, the natural space of Hamiltonians, on which the Gibbs state is well defined.
--
--   Differences from the source:
--   - reading: homogeneity $\|\eta A\|=\eta\|A\|$ → $\|\eta A\|=|\eta|\,\|A\|$ for every real $\eta$; reason: the printed form holds for $\eta\ge0$; for real $\eta$ it reads $|\eta|$ since $\|-A\|=\|A\|$, and the Lean form specializes to the printed one for $\eta\ge0$
--   - encoding: $\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14) → supremum minus infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors; reason: for Hermitian $A$ these are its largest and smallest eigenvalues
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Seminorm properties (Appendix A, after Eq. (A.14)), p. SM 2 (PDF p. 9)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Seminorm properties** (Appendix A, after Eq. (A.14), p. SM 2). For Hermitian `A`, `B` on a
finite-dimensional space and real `η`: `‖ηA‖ = |η| ‖A‖`, `‖A + B‖ ≤ ‖A‖ + ‖B‖`, `‖A‖ = 0` exactly
when `A` is a real multiple of the identity, and `H` and `H + ηI` have the same Gibbs state. -/
theorem seminorm_props {d : Type} [Fintype d] [DecidableEq d] :
    (∀ (A : Matrix d d ℂ), A.IsHermitian → ∀ η : ℝ,
        specSeminorm ((η : ℂ) • A) = |η| * specSeminorm A) ∧
    (∀ (A B : Matrix d d ℂ), A.IsHermitian → B.IsHermitian →
        specSeminorm (A + B) ≤ specSeminorm A + specSeminorm B) ∧
    (∀ (A : Matrix d d ℂ), A.IsHermitian →
        (specSeminorm A = 0 ↔ ∃ c : ℝ, A = (c : ℂ) • (1 : Matrix d d ℂ))) ∧
    (∀ (β η : ℝ) (H : Matrix d d ℂ), H.IsHermitian →
        gibbs β (H + (η : ℂ) • (1 : Matrix d d ℂ)) = gibbs β H) := by sorry

end PlanckThermal
