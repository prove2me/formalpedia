-- Prove2me | Theorems.hex_6c.hex_32.Thm_MFIrrev_Equilibrium_one_step_hjb
-- name    : MFIrrev.Equilibrium.one_step_hjb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:46:38.210043+00:00
-- url     : https://prove2.me/theorems/6c32821c-25ac-5c5b-bff2-7e0e74d28f50
-- title:
--   One-step HJB inequality: $E[V(e^{-\rho h}w(ZR,\varepsilon_{s+h})-w(Z,\varepsilon_s))]\le -hE[VF]+o(h)$
-- statement:
--   This is the one-step (discrete-time) form of Itô's formula for $e^{-\rho t}w(X_t,\varepsilon_t)$ combined with the HJB inequality, as used in the verification argument of Proposition 4.1.
--
--   Work in the setting of Section 2 with $\delta,\rho,c,\kappa>0$, $\sigma_j>0$ and $p_j\in(0,1)$. Let $w:[0,\infty)\times\{0,1\}\to\mathbb R$ be such that each $w(\cdot,j)$ is $C^2$ on $[0,\infty)$, $|w(y,j)|\le K(1+y^2)$ for some $K>0$, $w_y(y,j)\le\kappa$ for $y>0$, and the HJB inequality (the first line of the free-boundary problem (4.10)) holds:
--
--   $$\mathcal L w(y,j)-\rho\,w(y,j)+\eta_j\,y-c\,y^2\le 0,\qquad y>0,\ j\in\{0,1\},$$
--
--   where $\mathcal L w(y,j)=\tfrac12\sigma_j^2y^2w_{yy}(y,j)-\delta y\,w_y(y,j)+p_j\big(w(y,1-j)-w(y,j)\big)$ and $\eta_j$ is the running-profit coefficient ($\eta_j$ depends on the aggregate levels $Q$). Let $Y$ be the uncontrolled capacity started at $1$ and $R_{s,h}=Y_{s+h}/Y_s$.
--
--   Then there is a constant $C\ge0$ such that for every truncation level $n>0$ and every tolerance $e>0$ there is $h_0>0$ with the following property. For all $s\ge0$, $h\in(0,h_0]$, and all $\mathcal F_s$-measurable $V\ge0$, $Z>0$ with $E[V]<\infty$ and $E[VZ^2]<\infty$, the random variable below is integrable and
--
--   $$E\Big[V\big(e^{-\rho h}w(ZR_{s,h},\varepsilon_{s+h})-w(Z,\varepsilon_s)\big)\Big]\le -h\,E\big[V(\eta_{\varepsilon_s}Z-cZ^2)\big]+e\,h\,E\big[V(1+Z^2)\big]+C\,h\,E\big[V(1+Z^2)\mathbf 1_{\{Z>n\}}\big].$$
--
--   In words: over one time step of length $h$, starting from the $\mathcal F_s$-measurable state $Z$ and letting the capacity evolve without investment, the discounted value $w$ decreases on average by at least the running profit collected, up to an error $o(h)$ that is uniform on bounded states, plus a crude $O(h)$ error on the tail event $\{Z>n\}$. Summing this inequality over a time grid gives the supermartingale-type inequality behind the bound $w\ge J$ in the verification theorem.
--
--   **Formalization Note** $Y$ is `Y m S 1`, so $R_{s,h}$ is `Y m S 1 (s + h) ω / Y m S 1 s ω`; $\mathcal F_s$-measurability is `Measurable[S.ℱ s]`. The tail term is written with an `if n < Z ω` integrand.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27: application of Itô–Meyer's formula to e^{-ρt}w(X^I_t, ε_t) on [0,T], combined with the first inequality of the free-boundary problem (4.10), p. 14

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem one_step_hjb (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (hw_hjb : ∀ j, ∀ y : ℝ, 0 < y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 0 < n → ∀ e : ℝ, 0 < e → ∃ h0 : ℝ, 0 < h0 ∧
      ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ h0 → ∀ V Z : Ω → ℝ,
      Measurable[S.ℱ s] V → Measurable[S.ℱ s] Z → (∀ ω, 0 ≤ V ω) → (∀ ω, 0 < Z ω) →
      Integrable V P → Integrable (fun ω => V ω * Z ω ^ 2) P →
      Integrable (fun ω => V ω * (Real.exp (-(m.ρ * h)) *
        w (Z ω * (Y m S 1 (s + h) ω / Y m S 1 s ω)) (S.ε (s + h) ω) - w (Z ω) (S.ε s ω))) P ∧
      ∫ ω, V ω * (Real.exp (-(m.ρ * h)) *
        w (Z ω * (Y m S 1 (s + h) ω / Y m S 1 s ω)) (S.ε (s + h) ω) - w (Z ω) (S.ε s ω)) ∂P ≤
        -(h : ℝ) * ∫ ω, V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) ∂P
        + e * h * ∫ ω, V ω * (1 + Z ω ^ 2) ∂P
        + C * h * ∫ ω, (if n < Z ω then V ω * (1 + Z ω ^ 2) else 0) ∂P := by sorry
end MFIrrev.Equilibrium
