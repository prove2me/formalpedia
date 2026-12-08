-- Prove2me | Theorems.hex_6a.hex_5a.Thm_MFIrrev_Equilibrium_verif_finite_le_loc
-- name    : MFIrrev.Equilibrium.verif_finite_le_loc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T17:05:12.821496+00:00
-- url     : https://prove2.me/theorems/6a5a2c4c-ed1f-562f-8e0a-b641057a1943
-- title:
--   Finite-horizon verification upper bound in the waiting region
-- statement:
--   Work in the regime-switching setting of Section 2 with $\delta,\rho,c,\kappa,\sigma_j,\varphi_j,\zeta_j>0$, $p_j\in(0,1)$ and capacities $Q_j>0$, and write $\eta_j=\eta_j(Q)$ for the price coefficient in regime $j$. Let $a_1,a_2>0$ and let $w(\cdot,j)\in C^2([0,\infty))$, $j\in\{1,2\}$, satisfy the following conditions:
--
--   1. quadratic growth: $|w(y,j)|\le K(1+y^2)$ for some $K>0$;
--   2. $w_y(y,j)\le\kappa$ for all $y>0$, with equality for $0<y\le a_j$;
--   3. the HJB equation $(\mathcal L-\rho)w(y,j)+\eta_jy-cy^2=0$ for $y\ge a_j$.
--
--   Let $I$ be an admissible control from $(x,i)$, $x>0$, whose state process stays in the waiting region: $X^I_t\ge a_{\varepsilon_t}$ for all $t$. Then for every horizon $T\ge0$,
--
--   $$E_i\Big[e^{-\rho T}w(X^I_T,\varepsilon_T)+\int_0^Te^{-\rho t}\big(\eta_{\varepsilon_t}X^I_t-c(X^I_t)^2\big)\,dt-\kappa\int_{[0,T]}e^{-\rho t}Y_t\,de^{I_t}\Big]\le w(x,i),$$
--
--   where $E_i$ is the expectation conditional on $\varepsilon_0=i$, $Y$ is the uncontrolled state, and the last integral runs against the Lebesgue–Stieltjes measure of $t\mapsto e^{I_t}$ (including a jump at time $0$).
--
--   This is the finite-horizon upper bound of the verification theorem, localised to controls that keep the state above the barrier. Only the HJB equation in the waiting region enters, which is all that is known about the candidate value function of Proposition 4.1; applied to the reflection policy it gives one half of the identity $J(I^\star)=w$.
--
--   **Formalization Note** The Lebesgue–Stieltjes measure of $e^{I}$ is `expMeasure I ω`, the time integral is over `Icc 0 T` with the path evaluated at `t.toNNReal`, and the conditional expectation is the Bochner integral with respect to `Pcond P S i`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27: Itô–Meyer expansion of e^{-ρt}w(X^⋆_t, ε_t) with (A.5)–(A.7) along a control staying in {y ≥ a_j}, finite horizon T

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem verif_finite_le_loc (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (hS : IsSetting m P S) (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hw_eq : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (hw_flat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (hI : IsAdmissible m P S x i I)
    (hXa : ∀ t ω, a (S.ε t ω) ≤ X m S x I t ω) (T : ℝ≥0) :
    ∫ ω, (Real.exp (-m.ρ * T) * w (X m S x I T ω) (S.ε T ω)
        + (∫ t in Icc (0 : ℝ) T, Real.exp (-m.ρ * t) *
            (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω - m.c * X m S x I t.toNNReal ω ^ 2))
        - m.κ * (∫⁻ t in Icc (0 : ℝ) T,
            ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω)).toReal)
      ∂(Pcond P S i) ≤ w x i := by sorry
end MFIrrev.Equilibrium
