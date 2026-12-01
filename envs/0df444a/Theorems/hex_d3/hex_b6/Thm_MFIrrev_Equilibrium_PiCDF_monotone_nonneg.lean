-- Prove2me | Theorems.hex_d3.hex_b6.Thm_MFIrrev_Equilibrium_PiCDF_monotone_nonneg
-- name    : MFIrrev.Equilibrium.PiCDF_monotone_nonneg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:24:04.577997+00:00
-- url     : https://prove2.me/theorems/d3b66082-02ef-5910-b902-31a9066fbbbd
-- title:
--   §4.2, p. 21 — the candidate stationary CDF $\Pi(\cdot,j)$ of (4.32) is nondecreasing and nonnegative
-- statement:
--   Let $\delta,\sigma_1,\sigma_2>0$ and $p_1,p_2\in(0,1)$, let $\theta_1<\theta_2<0$ be two negative roots of $\bar\phi(\theta)=\phi_1(\theta)\phi_2(\theta)-p_1p_2$ of (4.29), where $\phi_i(\theta)=\tfrac12\sigma_i^2\theta^2+(\delta+\tfrac12\sigma_i^2)\theta-p_i$, let $b_1<b_2$ be log-barriers and let $(A_1,A_2,B_1,B_2)$ solve the linear system (4.31). Then for each regime $j\in\{1,2\}$ the function $z\mapsto\Pi(z,j)$ of (4.32),
--
--   $$\Pi(z,1)=\begin{cases}0,&z\le b_1,\\ A_1e^{\alpha_1^+(z-b_1)}+A_2e^{\alpha_1^-(z-b_1)},&b_1<z<b_2,\\ B_1e^{\theta_1(z-b_2)}+B_2e^{\theta_2(z-b_2)}+\pi_1,&z\ge b_2,\end{cases}\qquad \Pi(z,2)=\begin{cases}0,&z\le b_2,\\ -B_1\phi_{11}e^{\theta_1(z-b_2)}-B_2\phi_{12}e^{\theta_2(z-b_2)}+\pi_2,&z>b_2,\end{cases}$$
--
--   is nondecreasing on $\mathbb R$ and nonnegative.
--
--   This is the last step of the construction of the stationary law in §4.2 ("finally check that the candidate function is indeed non-decreasing", p. 21), which the paper leaves to the reader. It is what makes $\Pi(\cdot,j)$ a (sub-)distribution function, so that the formula of Proposition 4.6 for $\mu(\{x\le y\}\times\{j\})$ can be integrated to obtain the stationary means (4.35)–(4.36) of Corollary 4.7 and the tail of Theorem 2.4(ii).
--
--   **Formalization Note.** Regimes are `Fin 2` (index `0` is regime 1). $\alpha_1^\pm$ are the roots of $\phi_1$ as in (4.28), $\phi_{1i}=\phi_1(\theta_i)/p_2$ as in (4.30) and $\pi$ is the stationary law (2.1) of the chain.
-- source:
--   Aïd, Basei & Ferrari, A Stationary Mean-Field Equilibrium Model of Irreversible Investment in a Two-Regime Economy, arXiv:2305.00541v1, pp. 20–22, §4.2: (4.26)–(4.32), in particular p. 21 ("finally check that the candidate function is indeed non-decreasing")

import Mathlib
import Definitions.hex_93.hex_c4.Def_MFIrrev_Equilibrium_Analytic

open Set

namespace MFIrrev.Equilibrium

theorem PiCDF_monotone_nonneg (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 A1 A2 B1 B2 : ℝ) (hb : b1 < b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (hsys : Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2) (j : Fin 2) :
    Monotone (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) ∧
      ∀ z, 0 ≤ PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j := by sorry

end MFIrrev.Equilibrium
