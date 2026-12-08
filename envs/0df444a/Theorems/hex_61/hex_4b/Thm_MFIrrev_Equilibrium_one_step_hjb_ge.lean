-- Prove2me | Theorems.hex_61.hex_4b.Thm_MFIrrev_Equilibrium_one_step_hjb_ge
-- name    : MFIrrev.Equilibrium.one_step_hjb_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:50:27.506609+00:00
-- url     : https://prove2.me/theorems/614bc27d-1787-59a8-834c-d7c224d241bb
-- title:
--   One-step HJB lower bound in the waiting region
-- statement:
--   Work in the regime-switching setting of Section 2, with $\delta,\rho,c,\kappa,\sigma_j>0$ and switching intensities $p_j\in(0,1)$. Let $Y^1$ be the uncontrolled capacity (2.4) started at $1$, and for $s,h\ge0$ write $R_{s,h}=Y^1_{s+h}/Y^1_s$ for its growth factor over $[s,s+h]$.
--
--   Let $a_1,a_2>0$ be barriers, and let $w(\cdot,j)\in C^2([0,\infty))$ satisfy the following conditions:
--
--   1. quadratic growth, $|w(y,j)|\le K(1+y^2)$;
--   2. $w_y(y,j)=\kappa$ for $0<y\le a_j$, and $w_y\le\kappa$ everywhere;
--   3. the HJB equation $(\mathcal L-\rho)w(y,j)+\eta_jy-cy^2=0$ in the waiting region $y\ge a_j$.
--
--   Then there is a constant $C\ge0$ with the following property. For every truncation level $n>0$ and every tolerance $e>0$ there is $h_0>0$ such that, for all $s\ge0$, $0<h\le h_0$, every $\mathcal F_s$-measurable weight $V\ge0$, and every $\mathcal F_s$-measurable capacity level $Z>0$ in the waiting region ($Z\ge a_{\varepsilon_s}$) with $E[V]<\infty$ and $E[VZ^2]<\infty$, the one-step increment is integrable and
--
--   $$E\big[V\big(e^{-\rho h}w(ZR_{s,h},\varepsilon_{s+h})-w(Z,\varepsilon_s)\big)\big]\;\ge\;-h\,E\big[V(\eta_{\varepsilon_s}Z-cZ^2)\big]-e\,h\,E\big[V(1+Z^2)\big]-C\,h\,E\big[V(1+Z^2)\mathbf 1_{\{Z>n\}}\big].$$
--
--   This is the lower-bound counterpart of the one-step HJB estimate. On the waiting region the HJB inequality becomes an equality, so the discrete-time expansion of $e^{-\rho t}w(X_t,\varepsilon_t)$ along the barrier policy can be bounded from below as well. This is the step that turns the verification inequality of Proposition 4.1 into an equality for the optimal reflection policy $I^\star$.
--
--   **Formalization Note** The generator $\mathcal L$ is `genL` (diffusion part $\tfrac12\sigma_j^2y^2w_{yy}-\delta yw_y$ plus the switching part). Expectations are Bochner integrals with respect to $P$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27: Itô–Meyer expansion of e^{-ρt}w(X^⋆_t, ε_t) along the barrier policy I^⋆ of (4.11), where (4.10) holds with equality off the action region; capacity (2.4), generator (4.9)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem one_step_hjb_ge (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hw_eq : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (hw_flat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ)
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 0 < n → ∀ e : ℝ, 0 < e → ∃ h0 : ℝ, 0 < h0 ∧
      ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ h0 → ∀ V Z : Ω → ℝ,
      Measurable[S.ℱ s] V → Measurable[S.ℱ s] Z → (∀ ω, 0 ≤ V ω) → (∀ ω, 0 < Z ω) →
      (∀ ω, a (S.ε s ω) ≤ Z ω) →
      Integrable V P → Integrable (fun ω => V ω * Z ω ^ 2) P →
      Integrable (fun ω => V ω * (Real.exp (-(m.ρ * h)) *
        w (Z ω * (Y m S 1 (s + h) ω / Y m S 1 s ω)) (S.ε (s + h) ω) - w (Z ω) (S.ε s ω))) P ∧
      -(h : ℝ) * ∫ ω, V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) ∂P
        - e * h * ∫ ω, V ω * (1 + Z ω ^ 2) ∂P
        - C * h * ∫ ω, (if n < Z ω then V ω * (1 + Z ω ^ 2) else 0) ∂P ≤
      ∫ ω, V ω * (Real.exp (-(m.ρ * h)) *
        w (Z ω * (Y m S 1 (s + h) ω / Y m S 1 s ω)) (S.ε (s + h) ω) - w (Z ω) (S.ε s ω)) ∂P := by sorry
end MFIrrev.Equilibrium
