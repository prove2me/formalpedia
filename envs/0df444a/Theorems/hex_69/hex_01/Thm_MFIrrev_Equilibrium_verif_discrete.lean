-- Prove2me | Theorems.hex_69.hex_01.Thm_MFIrrev_Equilibrium_verif_discrete
-- name    : MFIrrev.Equilibrium.verif_discrete
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:47:27.77277+00:00
-- url     : https://prove2.me/theorems/69012962-eb17-54b7-bcd9-377d7ca8d345
-- title:
--   Discrete-time verification inequality for an HJB supersolution
-- statement:
--   This is the discrete-time form of the Itô–Meyer expansion behind the verification theorem (Proposition 4.1), for a candidate value function that is a supersolution of the HJB equation.
--
--   Work in the setting of Section 2 with $\delta,\rho,c,\kappa>0$, $\sigma_j>0$ and $0<p_j<1$. Let $Q_0,Q_1\in\mathbb R$ and let $w(\cdot,j)$, $j\in\{0,1\}$, be functions that satisfy the following conditions.
--
--   1. $w(\cdot,j)$ is $C^2$ on $[0,\infty)$.
--   2. $|w(y,j)|\le K(1+y^2)$ for some $K>0$.
--   3. $w'(y,j)\le\kappa$ for $y>0$.
--   4. $\mathcal L w(y,j)-\rho w(y,j)+\eta_j y-cy^2\le0$ for $y>0$, where $\mathcal L$ is the generator of $(X^0,\varepsilon)$ and $\eta_j=\varphi_j+\zeta_jQ_j^{-\alpha}$.
--
--   Let $x>0$, $i\in\{0,1\}$, let $I$ be a control, and let $X=X^I$ be the controlled capacity started at $x$. Write $B=\{\varepsilon_0=i\}$ and assume $E[\mathbf 1_B X_s^2]<\infty$ for every $s\ge0$.
--
--   Then there is a constant $C\ge0$ with the following property. For all $n>0$ and $e>0$ there is $h_0>0$ such that the inequality below holds for every $T>0$ and every $N\ge1$ with $h=T/N\le h_0$. In it, $t_k=kT/N$, $X_k=X_{t_k}$, $Y=X^0$ is the uncontrolled capacity started at $x$, and $V_k=e^{-\rho t_k}\mathbf 1_B$.
--
--   $$\begin{aligned}E\big[\mathbf 1_B e^{-\rho T}w(X_T,\varepsilon_T)\big]\le{}&P(B)\,w(x,i)+\kappa E\big[\mathbf 1_B\,x(e^{I_0}-1)\big]+\kappa\sum_{k=0}^{N-1}E\Big[\mathbf 1_B e^{-\rho t_{k+1}}Y_{t_{k+1}}\big(e^{I_{t_{k+1}}}-e^{I_{t_k}}\big)\Big]\\&+\sum_{k=0}^{N-1}\Big(-h\,E\big[V_k(\eta_{\varepsilon_{t_k}}X_k-cX_k^2)\big]+e\,h\,E\big[V_k(1+X_k^2)\big]+C\,h\,E\big[V_k(1+X_k^2)\mathbf 1_{\{X_k>n\}}\big]\Big).\end{aligned}$$
--
--   Letting $N\to\infty$, then $n\to\infty$ and $e\to0$, turns the right-hand side into $P(B)w(x,i)$ plus the expected discounted control cost $\kappa\int_{[0,T]}e^{-\rho t}X_t\circ dI_t$, minus the running profit $\int_0^Te^{-\rho t}(\eta_{\varepsilon_t}X_t-cX_t^2)\,dt$. This is the finite-horizon inequality of the verification theorem.
--
--   **Formalization Note** $\mathbf 1_B$ is written as `if S.ε 0 ω = i then 1 else 0`, grid points are elements of $\mathbb R_{\ge0}$, and the uncontrolled capacity with initial value $x$ is `Y m S x`. Expectations are Bochner integrals with respect to $P$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27: Itô–Meyer formula for e^{-ρt}w(X^I_t, ε_t) on [0,T] and the HJB inequality (4.4)-(4.5); capacity (2.4), controls p. 6, η of (2.7)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem verif_discrete (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (hw_hjb : ∀ j, ∀ y : ℝ, 0 < y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 ≤ 0)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 0 < n → ∀ e : ℝ, 0 < e → ∃ h0 : ℝ, 0 < h0 ∧
      ∀ (T : ℝ≥0) (N : ℕ), 0 < (T : ℝ) → 0 < N → ((T / N : ℝ≥0) : ℝ) ≤ h0 →
      ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (Real.exp (-m.ρ * T) * w (X m S x I T ω) (S.ε T ω)) ∂P ≤
        (P (S.ε 0 ⁻¹' {i})).toReal * w x i
        + m.κ * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (x * (Real.exp (I 0 ω) - 1)) ∂P
        + m.κ * ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
            (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
              (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P
        + ∑ k ∈ Finset.range N,
            (-((T / N : ℝ≥0) : ℝ) * ∫ ω, (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) *
                (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
                (eta m Q (S.ε (T * k / N) ω) * X m S x I (T * k / N) ω
                  - m.c * X m S x I (T * k / N) ω ^ 2) ∂P
            + e * ((T / N : ℝ≥0) : ℝ) * ∫ ω, (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) *
                (if S.ε 0 ω = i then (1 : ℝ) else 0)) * (1 + X m S x I (T * k / N) ω ^ 2) ∂P
            + C * ((T / N : ℝ≥0) : ℝ) * ∫ ω, (if n < X m S x I (T * k / N) ω then
                (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
                  (1 + X m S x I (T * k / N) ω ^ 2) else 0) ∂P) := by sorry
end MFIrrev.Equilibrium
