-- Prove2me | Theorems.hex_60.hex_bc.Thm_GMCPBandit_Regret_whole_estimate_mse
-- name    : GMCPBandit.Regret.whole_estimate_mse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:05:24.160437+00:00
-- url     : https://prove2.me/theorems/60bcfc02-bddd-5dd0-ab02-22e3af851ce2
-- title:
--   Mean-square convergence of the whole-sample estimator: $\mathbb E\|\beta^{\rm whole}_k(t)-\beta_k\|_1^2\le C_W/(t+1)$
-- statement:
--   Assume A.1, A.3, A.4 and A.5, with $d\ge1$, $|\mathcal K|\ge2$, $\mathcal P_x$ finite and concentrated on $\mathcal X$. Then there are constants $C_0^{\min}$ and $C_5^{\max}>0$ with the following property. Let $C_0\ge\max\{20,C_0^{\min}\}$, $0<C_5\le C_5^{\max}$ and $a\ge2304s/(\kappa p^*)$. Then there are $C_4>0$ and $C_W$, depending only on the model constants and on $C_0,C_5,a$, such that the following holds for every run of the G-MCP-Bandit with parameters $t_0=2C_0|\mathcal K|$, $h$, $\lambda_{1,0}=C_5$, $\lambda_{2,0}=C_4$ and $a$, on any probability space carrying the primitives, with any 2sWL selection rule and any tie-breaking rule. For every $k\in\mathcal K_o$ and every $t\ge0$,
--   $$
--   \mathbb E\Big[\big\|\beta^{\rm whole}_k(t)-\beta_k\big\|_1^2\Big]\ \le\ \frac{C_W}{t+1}.
--   $$
--
--   This is the mean-square form of Proposition 6, and it is the form in which the convergence of the whole-sample estimator enters the regret bound of Theorem 1. In each round the regret is charged to a margin event whose expected cost is proportional to the mean squared error. So an $O(1/t)$ bound summed over the horizon gives the $O(\log T)$ regret.
--
--   The bound combines five high-probability events at time $t$. The first is the restricted curvature of the all-rounds Hessian on $U_k$. The second bounds the number of forced explorations. The third bounds the number of rounds with an inaccurate first-level prediction. The fourth asks that at least $p^*t/2$ covariates fall in $U_k$. The fifth bounds the score of the whole sample. On their intersection, `whole_estimate_on_good_path` bounds the error by a multiple of the score, whose second moment is $O(t)$. Each failure probability is $O(1/t)$.
--
--   **Formalization Note** $C_4=32d\sigma x_{\max}/p^*$. The proof does not use the i.i.d. sub-sample of the paper's Proposition 5: the curvature is transferred deterministically from all rounds to the whole sample.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 19, Proposition 6 and its proof (pp. ec5, ec26–ec29, (EC.88)–(EC.123)); proof of Theorem 1 (pp. ec12–ec14)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

universe u

/-- **Mean-square error of the whole-sample estimator** (Proposition 6 in mean square, the form used in
the proof of Theorem 1). Under A.1 and A.3–A.5, with `t₀ = 2C₀|𝒦|` and `λ_{1,0} = C₅` in the ranges of the
first-level accuracy bound, and every `a ≥ 2304 s/(κ p*)`, there are `C₄ > 0` and `C_W`, independent of the
probability space and of `t`, such that for every optimal-region decision `k ∈ 𝒦_o` and every `t`,
`𝔼‖β^whole_k(t) − β_k‖₁² ≤ C_W/(t+1)`. -/
theorem whole_estimate_mse {d K : ℕ} [NeZero K] (hd : 1 ≤ d) (hK : 2 ≤ K)
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX] (hPX : PX 𝒳ᶜ = 0)
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ)
    (xmax s Rmax βmin b h pstar κ σ σ2 σ3 : ℝ) (Ko Ks : Finset (Fin K))
    (hglm : IsGLMFamily ν g Rmax) (hA1 : A1 𝒳 β xmax s Rmax βmin b)
    (hA3 : A3 𝒳 PX ν g β Ko Ks h pstar) (hA4 : A4 𝒳 PX ν g β Ko h s b κ)
    (hA5 : A5 g Rmax b xmax σ σ2 σ3) :
    ∃ C0min C5max : ℝ, 0 < C5max ∧ ∀ C0 : ℝ, max 20 C0min ≤ C0 →
    ∀ C5 : ℝ, 0 < C5 → C5 ≤ C5max →
    ∀ a : ℝ, 2304 * s / (κ * pstar) ≤ a →
    ∃ C4 CW : ℝ, 0 < C4 ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
    ∀ sel : WLSelector d, IsWLSelector g Rmax b sel →
    ∀ tb : ArgmaxRule K, IsArgmaxRule tb →
    ∀ k ∈ Ko, ∀ t : ℕ,
      ∫⁻ ω, ENNReal.ofReal (l1 (betaWhole ν g sel tb ⟨2 * C0 * K, h, C5, C4, a⟩ X R V A k t ω -
        β k) ^ 2) ∂P ≤ ENNReal.ofReal (CW / ((t : ℝ) + 1)) := by sorry

end GMCPBandit.Regret
