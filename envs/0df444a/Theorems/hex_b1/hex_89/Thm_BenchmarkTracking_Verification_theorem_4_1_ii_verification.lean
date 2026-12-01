-- Prove2me | Theorems.hex_b1.hex_89.Thm_BenchmarkTracking_Verification_theorem_4_1_ii_verification
-- name    : BenchmarkTracking.Verification.theorem_4_1_ii_verification
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T05:26:12.930672+00:00
-- url     : https://prove2.me/theorems/b189964f-1d59-585c-86ac-b00739d11e08
-- title:
--   Theorem 4.1(ii): verification inequality $J(x,h,z;\theta,c)\le u(x,h,z)$
-- statement:
--   This is the verification inequality of Theorem 4.1(ii).
--
--   Let the model parameters satisfy the standing assumptions, $\mu_Z>\kappa_2$ and $\sigma_B\neq0$. There is $\rho_0>0$ such that for every discount rate $\rho>\rho_0$ the following holds. Let $u$ be the function (4.1),
--   $$
--   u(x,h,z)=\inf_{y\in(0,\beta]}\big\{\hat u(y,h,z)+yx\big\},\qquad \hat u(y,h,z)=v\big(-\ln(y/\beta),h,z\big),
--   $$
--   where $v$ is the probabilistic representation (3.1), computed on any probability space carrying a standard three-dimensional Brownian motion $(B^0,B^1,B^2)$. Let $(\Omega,\mathcal F,\mathbb F,\mathbb P)$ be any filtered probability space satisfying the usual conditions and carrying a $d$-dimensional $\mathbb F$-Brownian motion $W$, and let $(\theta,c)\in\mathbb U^r$ be any admissible investment–consumption strategy. For the reflected surplus $X$ of (2.3) started at $x$, with injected capital $L^X$, the running-maximum distance $I$ of (2.4) started at $h$ and the benchmark GBM $Z$ started at $z$, one has for all $(x,h,z)\in\mathbb R^3_+$
--   $$
--   \mathbb E\Big[\int_0^\infty e^{-\rho t}\frac{c_t^p}p\,dt\Big]\;\le\;u(x,h,z)+\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho t}\,dL^X_t\Big],
--   $$
--   i.e. $J(x,h,z;\theta,c)\le u(x,h,z)$.
--
--   Together with Theorem 4.1(i) (that $u$ is a classical solution of the HJB equation (4.2)) and the optimality of the feedback strategy (4.3)–(4.4), this identifies $u$ as the value function of the auxiliary control problem (2.5).
--
--   **Formalization Note** The two expectations are compared in the extended reals: the utility term is $\frac1p$ times a `lintegral` of $e^{-\rho t}c_t^p$ with $c^p$ computed in $[0,\infty]$, and the cost term is a `lintegral` of the Lebesgue–Stieltjes integral against $L^X$; this form agrees with $J\le u$ whenever $J$ is defined. The threshold $\rho_0$ is asserted to exist, as in the mission's main theorem.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, pp. 18-19, Theorem 4.1(ii), last display; proof pp. 19-27

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE
import Definitions.hex_41.hex_d3.Def_BenchmarkTracking_Verification_Control

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem theorem_4_1_ii_verification {d : ℕ} (M : Params d) (hM : M.Standing) (hZ : M.kappa2 < M.muZ)
    (hσB : M.sigmaB ≠ 0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ < ρ →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (B : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin 3)), EthierKurtz.IsStandardBrownian P₀ B →
      (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (Pr : Measure Ω) (F : Filtration ℝ≥0 mΩ)
          (W : Ω → ℝ → Fin d → ℝ), IsControlBasis Pr F W →
        ∀ (θ : ℝ≥0 → Ω → (Fin d → ℝ)) (c : ℝ≥0 → Ω → ℝ) (J : Fin d → ℝ≥0 → Ω → ℝ),
          IsAdmissible M Pr F W θ c J →
          ∀ x h z : ℝ, 0 ≤ x → 0 ≤ h → 0 ≤ z →
            utilityTerm M ρ Pr c ≤
              (uPrimal M ρ P₀ B x h z : EReal) +
                (M.beta : EReal) * (costTerm M ρ Pr W θ c J x h z : EReal)) := by sorry

end BenchmarkTracking.Verification
