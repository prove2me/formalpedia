-- Prove2me | Theorems.hex_70.hex_6d.Thm_MFIrrev_Equilibrium_Sys431_exists_unique
-- name    : MFIrrev.Equilibrium.Sys431_exists_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:13:51.51523+00:00
-- url     : https://prove2.me/theorems/706dfc80-a773-5a47-bfbe-b9c1b3509ae5
-- title:
--   The linear system (4.31) has a unique solution
-- statement:
--   Let $0<p_1,p_2<1$, $\delta>0$, $\sigma_1,\sigma_2>0$, let $b_1<b_2$ be log-barriers and let $\theta_1<\theta_2<0$ be roots of $\bar\phi(\theta)=\phi_1(\theta)\phi_2(\theta)-p_1p_2$ of (4.29). Then the linear system (4.31) in the unknowns $(A_1,A_2,B_1,B_2)$,
--
--   $$\begin{aligned}
--   &A_1+A_2=0,\\
--   &e^{\alpha_1^+(b_2-b_1)}A_1+e^{\alpha_1^-(b_2-b_1)}A_2-B_1-B_2=\pi_1,\\
--   &\alpha_1^+e^{\alpha_1^+(b_2-b_1)}A_1+\alpha_1^-e^{\alpha_1^-(b_2-b_1)}A_2-\theta_1B_1-\theta_2B_2=0,\\
--   &\phi_{11}B_1+\phi_{12}B_2=\pi_2,
--   \end{aligned}$$
--
--   with $\phi_{1i}=\phi_1(\theta_i)/p_2$, has exactly one solution.
--
--   This is the solvability of (4.31) asserted in Section 4.2 and made explicit in the proof of Proposition 4.6 (Appendix A), where the solution is written with the common denominator $D>0$. It provides the hypotheses `hsys` and `hsys_unique` of Proposition 4.6, Corollary 4.7 and Theorem 2.4(ii) for every pair of barriers $0<a_1<a_2$.
--
--   **Formalization Note** Regime index `0` is the paper's regime 1; $b_i=\ln a_i$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Section 4.2, system (4.31) (p. 22), and Appendix A, proof of Proposition 4.6 (pp. 28–29): explicit solution A1 = p2Â1/((p1+p2)D), ..., with D > 0

import Mathlib
import Definitions.hex_93.hex_c4.Def_MFIrrev_Equilibrium_Analytic

namespace MFIrrev.Equilibrium
theorem Sys431_exists_unique (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 : ℝ) (hb : b1 < b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0) :
    ∃ A1 A2 B1 B2 : ℝ, Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2 ∧
      ∀ A1' A2' B1' B2' : ℝ, Sys431 m b1 b2 θ1 θ2 A1' A2' B1' B2' →
        A1' = A1 ∧ A2' = A2 ∧ B1' = B1 ∧ B2' = B2 := by sorry
end MFIrrev.Equilibrium
