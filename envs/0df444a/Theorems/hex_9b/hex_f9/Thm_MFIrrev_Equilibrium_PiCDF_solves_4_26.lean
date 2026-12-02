-- Prove2me | Theorems.hex_9b.hex_f9.Thm_MFIrrev_Equilibrium_PiCDF_solves_4_26
-- name    : MFIrrev.Equilibrium.PiCDF_solves_4_26
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:36:48.278997+00:00
-- url     : https://prove2.me/theorems/9bf9f1c3-8f14-523a-ae89-9c94690de694
-- title:
--   The function $\Pi$ of (4.32) solves the stationary boundary-value problem (4.26)
-- statement:
--   Let $\delta>0$, $\sigma_1,\sigma_2>0$ and $0<p_1,p_2<1$. Let $b_1<b_2$, let $\theta_1<\theta_2<0$ be roots of $\bar\phi(\theta)=\phi_1(\theta)\phi_2(\theta)-p_1p_2$ (4.29), and let $(A_1,A_2,B_1,B_2)$ solve the linear system (4.31). Let $\Pi(z,i)$ be the function (4.32):
--
--   $$\Pi(z,1)=\begin{cases}0,&z\le b_1,\\ A_1e^{\alpha_1^+(z-b_1)}+A_2e^{\alpha_1^-(z-b_1)},&b_1<z<b_2,\\ B_1e^{\theta_1(z-b_2)}+B_2e^{\theta_2(z-b_2)}+\pi_1,&z\ge b_2,\end{cases}\qquad \Pi(z,2)=\begin{cases}0,&z\le b_2,\\ -B_1\phi_{11}e^{\theta_1(z-b_2)}-B_2\phi_{12}e^{\theta_2(z-b_2)}+\pi_2,&z>b_2.\end{cases}$$
--
--   Then $\Pi$ solves the boundary-value problem (4.26) with the regularity required in Section 4.2:
--
--   1. $\Pi(z,1)=0$ for $z<b_1$ and $\Pi(z,2)=0$ for $z<b_2$;
--   2. both components are continuous on $\mathbb R$; $\Pi(\cdot,1)\in C^1(\mathbb R\setminus\{b_1\})\cap C^2(\mathbb R\setminus\{b_1,b_2\})$ and $\Pi(\cdot,2)\in C^2(\mathbb R\setminus\{b_2\})$;
--   3. for $i=1,2$ and every $z>b_i$ with $z\ne b_2$,
--   $$\tfrac12\sigma_i^2\,\Pi''(z,i)+\big(\delta+\tfrac12\sigma_i^2\big)\Pi'(z,i)+\sum_{j=1}^2P_{ji}\,\Pi(z,j)=0;$$
--   4. $\Pi(z,i)\to\pi_i$ as $z\to\infty$.
--
--   This is the analytic half of Proposition 4.6: the explicit $\Pi$ built in Section 4.2 satisfies the forward (Kolmogorov) characterization of the stationary distribution of the reflected log-capacity $(Z_t,\varepsilon_t)$.
--
--   **Formalization Note** The coupling term is $\sum_jP_{ji}\Pi(z,j)$ (transpose of the generator), which is the form for which the constants $\pi_i$ solve the system and for which (4.30) holds; the display (4.26) prints $\sum_jP_{ij}\Pi(z,j)$. Regime index `0` is the paper's regime 1; derivatives are Lean's `deriv`, and the equation is required at points where $\Pi(\cdot,i)$ is twice differentiable.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Section 4.2, equations (4.26)–(4.32) (pp. 20–22): construction of Π and its regularity conditions

import Mathlib
import Definitions.hex_93.hex_c4.Def_MFIrrev_Equilibrium_Analytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem PiCDF_solves_4_26 (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 A1 A2 B1 B2 : ℝ) (hb : b1 < b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (hsys : Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2) :
    (∀ z, z < b1 → PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0 = 0) ∧
    (∀ z, z < b2 → PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1 = 0) ∧
    (∀ j, Continuous fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) ∧
    ContDiffOn ℝ 1 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) {b1}ᶜ ∧
    ContDiffOn ℝ 2 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) {b1, b2}ᶜ ∧
    ContDiffOn ℝ 2 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1) {b2}ᶜ ∧
    (∀ j, ∀ z, ![b1, b2] j < z → z ≠ b2 →
      m.σ j ^ 2 / 2 * deriv (deriv fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + (m.δ + m.σ j ^ 2 / 2) * deriv (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + ∑ k, genMat m k j * PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z k = 0) ∧
    (∀ j, Tendsto (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) atTop (𝓝 (piStat m j))) := by sorry
end MFIrrev.Equilibrium
