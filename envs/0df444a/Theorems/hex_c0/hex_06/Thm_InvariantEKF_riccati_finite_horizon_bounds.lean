-- Prove2me | Theorems.hex_c0.hex_06.Thm_InvariantEKF_riccati_finite_horizon_bounds
-- name    : InvariantEKF.riccati_finite_horizon_bounds
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-03T18:11:50.591859+00:00
-- url     : https://prove2.me/theorems/c0060c43-948b-51da-a3ed-d851b9a8dc2c
-- title:
--   Uniform finite-horizon Riccati covariance bounds under comparable tuning
-- statement:
--   Consider a continuous-discrete linear system with transition matrix $\Phi_s^t$ of $\dot{x} = A_t x$, observation matrix $H$, reference positive semidefinite process-noise matrices $Q_{\mathrm{true}}(s)$, and measurement-noise matrices $N_{\mathrm{true}}(n)$ satisfying the Deyst--Price controllability and observability conditions with horizon $M \ge 1$ and constants $\alpha_1, \alpha_2, \beta_1, \beta_2, \delta_1, \delta_2, \delta_3 > 0$, together with intra-step transition boundedness $(\Phi_s^t)^T \Phi_s^t \preceq c I$. For any positive definite initial covariance $P_0 \succ 0$, there exist constants $\gamma_{\min}, \gamma_{\max} > 0$ — **independent of the initial time $t_0 \ge 0$, the finite horizon $m \ge \lfloor t_0 / \Delta t \rfloor$, and the particular perturbed matrices $Q_{\mathrm{est}}, N_{\mathrm{est}}$** — such that whenever a Riccati run $P$ starting from $P_0$ at $t_0$ uses perturbed matrices satisfying
--   $$\tfrac{1}{2} Q_{\mathrm{true}}(t) \preceq Q_{\mathrm{est}, n}(t) \preceq 2 Q_{\mathrm{true}}(t), \qquad \tfrac{1}{2} N_{\mathrm{true}}(n+1) \preceq N_{\mathrm{est}}(n+1) \preceq 2 N_{\mathrm{true}}(n+1)$$
--   on all segments $n \in [\lfloor t_0 / \Delta t \rfloor, m]$, every post-update covariance $P_k^+$ ($k \in [\lfloor t_0 / \Delta t \rfloor, m+1]$) and every continuous-time covariance $P_n(t)$ ($t \in [\max(t_0, n\Delta t), (n+1)\Delta t]$) is positive definite and satisfies
--   $$\gamma_{\min} I \preceq P \preceq \gamma_{\max} I.$$
-- source:
--   Barrau and Bonnabel, The invariant extended Kalman filter as a stable observer, arXiv:1410.1465v4 (2015), Appendix C, Lemma 4 and review of Deyst-Price (1968), pp. 27-28

import Mathlib
import Definitions.hex_68.hex_7e.Def_InvariantEKF_Basic

open MeasureTheory Matrix Filter Topology

namespace InvariantEKF

theorem riccati_finite_horizon_bounds {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hPhi : IsTransitionMatrix A Phi) (H : Matrix ι (Fin d) ℝ)
    (Q_true : ℝ → Matrix (Fin d) (Fin d) ℝ) (N_true : ℕ → Matrix ι ι ℝ)
    (hQ_true_psd : ∀ s, (Q_true s).PosSemidef)
    (dt : ℝ) (hdt : 0 < dt)
    (α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c : ℝ) (M : ℕ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) (hM : 1 ≤ M)
    (hDP : DeystPriceConditions dt Phi Q_true H N_true α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ M)
    (hbdd : BoundedTransition dt Phi c)
    (P0 : Matrix (Fin d) (Fin d) ℝ) (hP0 : P0.PosDef) :
    ∃ γmin γmax : ℝ, 0 < γmin ∧ 0 < γmax ∧
      ∀ (t0 : ℝ), 0 ≤ t0 → ∀ (m : ℕ), ⌊t0 / dt⌋₊ ≤ m →
        ∀ (Q_est : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ) (N_est : ℕ → Matrix ι ι ℝ)
          (Ps : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ),
          IsRiccatiRun A H Q_est (fun n => N_est (n + 1)) dt t0 P0 Ps →
          (∀ n ∈ Set.Icc ⌊t0 / dt⌋₊ m, ∀ t ∈ segIcc t0 dt n,
            (Q_est n t).PosSemidef ∧
            LoewnerLE ((2 : ℝ)⁻¹ • Q_true t) (Q_est n t) ∧
            LoewnerLE (Q_est n t) ((2 : ℝ) • Q_true t)) →
          (∀ n ∈ Set.Icc ⌊t0 / dt⌋₊ m,
            LoewnerLE ((2 : ℝ)⁻¹ • N_true (n + 1)) (N_est (n + 1)) ∧
            LoewnerLE (N_est (n + 1)) ((2 : ℝ) • N_true (n + 1))) →
          (∀ k ∈ Set.Icc ⌊t0 / dt⌋₊ (m + 1),
            (Ps k (max t0 ((k : ℝ) * dt))).PosDef ∧
            LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps k (max t0 ((k : ℝ) * dt))) ∧
            LoewnerLE (Ps k (max t0 ((k : ℝ) * dt))) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
          (∀ n ∈ Set.Icc ⌊t0 / dt⌋₊ m, ∀ t ∈ segIcc t0 dt n,
            (Ps n t).PosDef ∧
            LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps n t) ∧
            LoewnerLE (Ps n t) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ))) := by sorry

end InvariantEKF
