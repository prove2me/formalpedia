-- Prove2me | Theorems.hex_78.hex_f7.Thm_InfoRelaxTS_Gap_theorem_2_ts_ge_fh
-- name    : InfoRelaxTS.Gap.theorem_2_ts_ge_fh
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:37:20.444601+00:00
-- url     : https://prove2.me/theorems/78f78fbb-9882-5829-a5d5-eae1af8eb45a
-- title:
--   Theorem 2 (part): $W^{\mathrm{TS}}(T,y)\ge W^{\mathrm{IRS.FH}}(T,y)$
-- statement:
--   This is the inequality $W^{\mathrm{TS}}(T,y)\ge W^{\mathrm{IRS.FH}}(T,y)$ of Theorem 2 (eq. (124)) of Min, Maglaras and Moallemi, in the conjugate natural-exponential-family setting of Theorem 3.
--
--   Consider $K$ arms with natural-exponential-family rewards whose log-partition functions are $C^2$ with $A_b''\le L$, and a belief $y$ under which every arm's conjugate prior is proper. For $\omega\sim\mathcal I(y)$ let $\theta_a$ be arm $a$'s parameter, $\mu_a(\theta_a)$ its mean reward, and $\hat\mu_{a,i}$ the posterior predictive mean of arm $a$ after its first $i$ rewards. The performance bounds of Thompson sampling and IRS.FH are
--   $$
--   W^{\mathrm{TS}}(T,y)=T\,\mathbb E\Big[\max_a\mu_a(\theta_a)\Big],\qquad W^{\mathrm{IRS.FH}}(T,y)=T\,\mathbb E\Big[\max_a\hat\mu_{a,T-1}\Big].
--   $$
--   Then for every horizon $T$,
--   $$
--   W^{\mathrm{IRS.FH}}(T,y)\le W^{\mathrm{TS}}(T,y).
--   $$
--
--   The FH penalty replaces the unknown mean $\mu_a$ by its posterior estimate $\hat\mu_{a,T-1}=\mathbb E[\mu_a\mid R_{a,1},\dots,R_{a,T-1}]$. Because the maximum is convex, this can only lower the bound. Together with $W^{\mathrm{IRS.FH}}\ge W^{\mathrm{IRS.V\text{-}Zero}}$ it gives the monotone IRS hierarchy of Theorem 2.
--
--   **Formalization Note** $W^{\mathrm{TS}}$ is `WTS`, computed under the prior law of $\theta$, and $W^{\mathrm{IRS.FH}}$ is `WFH`, computed under the outcome law $\mathcal I(y)$, both from the shared setting file.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Theorem 2 (eq. (58), p. 25) and Appendix D.3.1, eq. (124), p. 57

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem theorem_2_ts_ge_fh {K : ℕ} [NeZero K] (M : NEFModel K) (L : ℝ)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (T : ℕ) :
    WFH M T y ≤ WTS M T y := by sorry

end InfoRelaxTS.Gap
