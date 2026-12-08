-- Prove2me | Theorems.hex_9b.hex_d3.Thm_MFIrrev_Equilibrium_verif_finite_le
-- name    : MFIrrev.Equilibrium.verif_finite_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:31:48.115173+00:00
-- url     : https://prove2.me/theorems/9bd3f2bb-313f-528f-bc11-695bcc572e48
-- title:
--   Finite-horizon verification inequality $\mathcal V_T(I)\le w(x,i)$
-- statement:
--   Work in the setting of Section 2 under the standing assumptions of Section 4 (in particular $\rho>2\bar\sigma^2$ with $\bar\sigma^2=\max_j\sigma_j^2$), with a fixed aggregate production $Q\in(0,\infty)^2$ and inverse demand $\eta_j=\varphi_j+\zeta_jQ_j^{-\alpha}$. For a control $I$ write $X^I_t=Y_t e^{I_t}$ for the controlled capacity (2.4), where $Y$ is the uncontrolled capacity started at $x>0$, and write $P_{(x,i)}=P(\,\cdot\mid\varepsilon_0=i)$. Let $w:[0,\infty)\times\{1,2\}\to\mathbb R$ be such that $w(\cdot,j)\in C^2([0,\infty))$ and $|w(y,j)|\le K(1+y^2)$ for some $K>0$. Let $\mathcal L$ be the generator (4.6):
--
--   $$\mathcal Lw(y,j)=\tfrac12\sigma_j^2y^2w_{yy}(y,j)-\delta y\,w_y(y,j)+\sum_k p_{jk}\,w(y,k).$$
--
--   Assume that $w_y(y,j)\le\kappa$ and
--
--   $$\mathcal Lw(y,j)-\rho\,w(y,j)+\eta_jy-cy^2\le0\qquad\text{for all }y>0,\ j\in\{1,2\}.$$
--
--   Then for every $x>0$, $i\in\{1,2\}$, every admissible control $I\in\mathcal A$ (2.5) and every horizon $T\ge0$, with
--
--   $$\mathcal V_T(I)=E_{(x,i)}\Big[e^{-\rho T}w(X^I_T,\varepsilon_T)+\int_0^Te^{-\rho t}\big(\eta_{\varepsilon_t}X^I_t-c(X^I_t)^2\big)dt-\kappa\int_{[0,T]}e^{-\rho t}X^I_t\circ dI_t\Big],$$
--
--   one has $\mathcal V_T(I)\le w(x,i)$.
--
--   This is the finite-horizon inequality obtained in the proof of the verification theorem by applying Itô–Meyer's formula to $e^{-\rho t}w(X^I_t,\varepsilon_t)$ on $[0,T]$ and bounding the jump terms by $\kappa$, i.e. the combination of (A.9) and (A.10). Letting $T\to\infty$ yields $J_{(x,i)}(I,Q)\le w(x,i)$.
--
--   **Formalization Note** As in the definition of the profit functional (2.6), the investment cost $\int_{[0,T]}e^{-\rho t}X^I_t\circ dI_t$ is computed as $\int_{[0,T]}e^{-\rho t}Y_t\,d(e^{I})_t$ against the Stieltjes measure of $t\mapsto e^{I_t}$ (`expMeasure`), which includes the initial jump $x(e^{I_0}-1)$ at time $0$. The expectation is a Bochner integral under $P_{(x,i)}$, and $T$ ranges over $[0,\infty)$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (verification theorem), eqs. (A.9)–(A.10) and the subsequent limit T → ∞, pp. 26–27; generator (4.6), barrier control (4.11), HJB system (4.10)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem verif_finite_le (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (hw_hjb : ∀ j, ∀ y : ℝ, 0 < y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 ≤ 0)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (hI : IsAdmissible m P S x i I) (T : ℝ≥0) :
    ∫ ω, (Real.exp (-m.ρ * T) * w (X m S x I T ω) (S.ε T ω)
        + (∫ t in Icc (0 : ℝ) T, Real.exp (-m.ρ * t) *
            (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω - m.c * X m S x I t.toNNReal ω ^ 2))
        - m.κ * (∫⁻ t in Icc (0 : ℝ) T,
            ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω)).toReal)
      ∂(Pcond P S i) ≤ w x i := by sorry
end MFIrrev.Equilibrium
