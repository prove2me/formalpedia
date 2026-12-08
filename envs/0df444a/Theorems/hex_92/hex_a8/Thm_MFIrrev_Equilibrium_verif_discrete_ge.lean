-- Prove2me | Theorems.hex_92.hex_a8.Thm_MFIrrev_Equilibrium_verif_discrete_ge
-- name    : MFIrrev.Equilibrium.verif_discrete_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:12:42.758533+00:00
-- url     : https://prove2.me/theorems/92a898bb-e0c6-5310-8e22-307d260d6027
-- title:
--   Discrete verification lower bound in the waiting region
-- statement:
--   Work in the regime-switching setting of Section 2 with $\delta,\rho,c,\kappa,\sigma_j>0$ and $p_j\in(0,1)$. Let $a_1,a_2>0$, and let $w(\cdot,j)\in C^2([0,\infty))$ satisfy the following conditions:
--
--   1. quadratic growth;
--   2. $w_y=\kappa$ on $(0,a_j]$ and $w_y\le\kappa$ everywhere;
--   3. the HJB equation $(\mathcal L-\rho)w+\eta_jy-cy^2=0$ for $y\ge a_j$.
--
--   Let $I$ be a control whose capacity stays in the waiting region, $X^I_t\ge a_{\varepsilon_t}$ for all $t$, and let $E[\mathbf 1_BX_s^2]<\infty$ for all $s$, where $B=\{\varepsilon_0=i\}$. Write $h=T/N$, $t_k=kh$, $V_k=e^{-\rho t_k}\mathbf 1_B$, $\Delta A_k=Y_{t_{k+1}}(e^{I_{t_{k+1}}}-e^{I_{t_k}})$, and $(u)^+=\max(u,0)$.
--
--   Then there are constants $B_0,C\ge0$ such that for every $n>0$ and $e>0$ there is $h_0>0$ with the following property. For all $T>0$ and $N\ge1$ with $h\le h_0$,
--
--   $$\begin{aligned}E[\mathbf 1_Be^{-\rho T}w(X_T,\varepsilon_T)]\ge{}&P(B)w(x,i)+\kappa E[\mathbf 1_Bx(e^{I_0}-1)]-B_0E[\mathbf 1_Bx(e^{I_0}-1)(X_0-a_{\varepsilon_0})^+]\\&+\kappa\sum_kE[\mathbf 1_Be^{-\rho t_{k+1}}\Delta A_k]-B_0\sum_kE[\mathbf 1_Be^{-\rho t_{k+1}}\Delta A_k(X_{t_{k+1}}-a_{\varepsilon_{t_{k+1}}})^+]\\&+\sum_k\Big(-hE[V_k(\eta X_k-cX_k^2)]-ehE[V_k(1+X_k^2)]-ChE[V_k(1+X_k^2)\mathbf 1_{X_k>n}]\Big).\end{aligned}$$
--
--   This is the discrete-time lower bound in the verification theorem. It is the counterpart, for controls that keep the state in the waiting region, of the discrete upper bound behind $J\le w$. The two error terms weighted by $(X-a_\varepsilon)^+$ measure how much control is exerted away from the barrier. For the reflection policy $I^\star$, which acts only on the barrier, they vanish in the limit $h\to0$, and the bound turns into the equality $J(I^\star)=w$ of Proposition 4.1.
--
--   **Formalization Note** Grid points are `T * k / N` in $\mathbb R_{\ge0}$. Expectations are Bochner integrals with respect to $P$, and the indicator of $B$ is written as an `if`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27: Itô–Meyer expansion of e^{-ρt}w(X^⋆_t, ε_t) along I^⋆ with (A.5)–(A.7); time-discretised version

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem verif_discrete_ge (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hw_eq : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (hw_flat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ)
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I)
    (hXa : ∀ t ω, a (S.ε t ω) ≤ X m S x I t ω)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ n : ℝ, 0 < n → ∀ e : ℝ, 0 < e → ∃ h0 : ℝ, 0 < h0 ∧
      ∀ (T : ℝ≥0) (N : ℕ), 0 < (T : ℝ) → 0 < N → ((T / N : ℝ≥0) : ℝ) ≤ h0 →
        (P (S.ε 0 ⁻¹' {i})).toReal * w x i
        + m.κ * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (x * (Real.exp (I 0 ω) - 1)) ∂P
        - B * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * ((x * (Real.exp (I 0 ω) - 1)) *
            max (X m S x I 0 ω - a (S.ε 0 ω)) 0) ∂P
        + m.κ * ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
            (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
              (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P
        - B * ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
            (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
              (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) *
                max (X m S x I (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) ∂P
        + ∑ k ∈ Finset.range N,
            (-((T / N : ℝ≥0) : ℝ) * ∫ ω, (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) *
                (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
                (eta m Q (S.ε (T * k / N) ω) * X m S x I (T * k / N) ω
                  - m.c * X m S x I (T * k / N) ω ^ 2) ∂P
            - e * ((T / N : ℝ≥0) : ℝ) * ∫ ω, (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) *
                (if S.ε 0 ω = i then (1 : ℝ) else 0)) * (1 + X m S x I (T * k / N) ω ^ 2) ∂P
            - C * ((T / N : ℝ≥0) : ℝ) * ∫ ω, (if n < X m S x I (T * k / N) ω then
                (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
                  (1 + X m S x I (T * k / N) ω ^ 2) else 0) ∂P) ≤
      ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (Real.exp (-m.ρ * T) * w (X m S x I T ω) (S.ε T ω)) ∂P := by sorry
end MFIrrev.Equilibrium
