-- Prove2me | Theorems.hex_a7.hex_c5.Thm_DynPrincipalAgent_HJB_exp_bmo_mart
-- name    : DynPrincipalAgent.HJB.exp_bmo_mart
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:37:01.674317+00:00
-- url     : https://prove2.me/theorems/a7c5a1ca-1b45-5625-83a6-e97b085a53e2
-- title:
--   Martingale property of a BMO stochastic exponential
-- statement:
--   Let $B$ be the Brownian motion of the setting, $0\le t\le T$, and $\mathbb F^t=(\mathcal F^t_u)_u$ the Brownian filtration started at time $t$. Let $\beta$ be a process with $\beta\mathbf 1_{[t,\infty)}$ square-integrable and progressive, satisfying the BMO condition with constant $K$:
--   $$\mathbb E\Big[\mathbf 1_A\int_s^T|\beta_r|^2dr\Big]\le K\,P(A)\qquad\text{for all } s\in[t,T],\ A\in\mathcal F^t_s,$$
--   and let $I$ be its Itô integral $I_u=\int_0^u\beta_r\mathbf 1_{[t,\infty)}(r)\,dB_r$. Write
--   $$\mathcal E_u=\exp\Big(I_u-I_t-\frac12\int_t^u|\beta_r|^2dr\Big),\qquad u\in[t,T].$$
--   Then for every $s\in[t,T]$ and every $A\in\mathcal F^t_s$,
--   $$\mathbb E\big[\mathbf 1_A\,\mathcal E_T\big]=\mathbb E\big[\mathbf 1_A\,\mathcal E_s\big].$$
--
--   In other words, the stochastic exponential of a BMO integrand is a true martingale on $[t,T]$, not only a supermartingale. Equivalently, the Girsanov measure $dQ=\mathcal E_T\,dP$ restricted to $\mathcal F^t_s$ has density $\mathcal E_s$. It is used, together with the $A_\infty$ estimate, in Kazamaki's proof that BMO is preserved under the change of measure used around (2.3)–(2.4) of the paper.
--
--   **Formalization Note** Both expectations are lower Lebesgue integrals of the nonnegative exponentials; the energies are Bochner integrals over closed intervals.
-- source:
--   N. Kazamaki, Continuous Exponential Martingales and BMO, LNM 1579, Springer 1994, Theorem 2.3 (BMO exponentials are uniformly integrable martingales); used for (2.3)–(2.4) and Lemma 2.5 of J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem exp_bmo_mart {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (β I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[S.filt t s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P =
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I s ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2)) ∂S.P := by sorry
end DynPrincipalAgent.HJB
