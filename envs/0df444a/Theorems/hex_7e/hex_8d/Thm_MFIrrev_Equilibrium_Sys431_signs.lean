-- Prove2me | Theorems.hex_7e.hex_8d.Thm_MFIrrev_Equilibrium_Sys431_signs
-- name    : MFIrrev.Equilibrium.Sys431_signs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:53:05.669187+00:00
-- url     : https://prove2.me/theorems/7e8d46d6-44f6-5c85-94a3-e0a0d80dfd81
-- title:
--   Sign facts for the solution of (4.31)
-- statement:
--   Let $0<p_1,p_2<1$, $\delta>0$, $\sigma_1,\sigma_2>0$, let $b_1<b_2$ be log-barriers, and let $\theta_1<\theta_2<0$ be roots of $\bar\phi(\theta)=\phi_1(\theta)\phi_2(\theta)-p_1p_2$ from (4.29), where $\phi_1(\theta)=\tfrac12\sigma_1^2\theta^2+(\delta+\tfrac12\sigma_1^2)\theta-p_1$. Write $\phi_{1i}=\phi_1(\theta_i)/p_2$ as in (4.30). If $(A_1,A_2,B_1,B_2)$ solves the linear system (4.31), then
--
--   1. $A_1>0$;
--   2. $B_2<0$;
--   3. $\theta_1B_1+\theta_2B_2>0$;
--   4. $\theta_1B_1\phi_{11}+\theta_2B_2\phi_{12}\le 0$;
--   5. $\phi_{11}>0$ and $\phi_{12}<0$ (this is (A.19)).
--
--   These are the sign facts established in the proof of Proposition 4.6 (Appendix A): (1) gives $\Pi'(\cdot,1)\ge0$ on $(b_1,b_2)$, (2)–(3) give $\Pi'(\cdot,1)\ge0$ on $(b_2,\infty)$, and (4) is the slope of $\Pi(\cdot,2)$ at $b_2^+$ (up to the factor $-1$), which together with (5) gives $\Pi'(\cdot,2)\ge0$ on $(b_2,\infty)$. They are also what makes the Pareto-tail constant of Theorem 2.4(ii) positive.
--
--   **Formalization Note** Regime index `0` is the paper's regime 1; `phi1i m θ` is $\phi_1(\theta)/p_2$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.6, pp. 28–30, (A.18)–(A.19) and the sign claims A1>0, θ1B1+θ2B2>0, B2<0, Π'(z,2)≥0

import Mathlib
import Definitions.hex_93.hex_c4.Def_MFIrrev_Equilibrium_Analytic

namespace MFIrrev.Equilibrium
theorem Sys431_signs (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 A1 A2 B1 B2 : ℝ) (hb : b1 < b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (hsys : Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2) :
    0 < A1 ∧ B2 < 0 ∧ 0 < θ1 * B1 + θ2 * B2 ∧
      θ1 * B1 * phi1i m θ1 + θ2 * B2 * phi1i m θ2 ≤ 0 ∧
      0 < phi1i m θ1 ∧ phi1i m θ2 < 0 := by sorry
end MFIrrev.Equilibrium
