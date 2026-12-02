-- Prove2me | Theorems.hex_6b.hex_1c.Thm_InfoRelaxTS_Gap_proposition_1_fh_action_tendsto
-- name    : InfoRelaxTS.Gap.proposition_1_fh_action_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:44:16.731642+00:00
-- url     : https://prove2.me/theorems/6b1cd9a5-dcc6-58c1-a883-712260baa8ad
-- title:
--   Proposition 1 (55): IRS.FH's action law converges to Thompson sampling's
-- statement:
--   This is the first half, eq. (55), of Proposition 1 (asymptotic behavior) of Min, Maglaras and Moallemi, in the conjugate natural-exponential-family setting of Theorem 3.
--
--   Consider $K$ arms with natural-exponential-family rewards whose log-partition functions are $C^2$ with $A_b''\le L$, and a belief $y$ under which every arm's conjugate prior is proper. Assume that the mean rewards of distinct arms differ almost surely under the prior:
--   $$
--   \mu_i(\theta_i)\ne\mu_j(\theta_j)\quad\text{for all } i\ne j,\ \text{almost surely}.
--   $$
--   Let $A^{\mathrm{IRS.FH}}(T,y)$ be the action of IRS.FH at remaining horizon $T$: it draws $\tilde\omega\sim\mathcal I(y)$ and plays $\arg\max_a\hat\mu_{a,T-1}(\tilde\omega)$. Let $A^{\mathrm{TS}}(y)$ be the action of Thompson sampling: it draws $\tilde\theta$ from the prior and plays $\arg\max_a\mu_a(\tilde\theta_a)$. Both use the same arbitrary measurable tie-break. Then for every arm $a$,
--   $$
--   \lim_{T\to\infty}\mathbb P\big[A^{\mathrm{IRS.FH}}(T,y)=a\big]=\mathbb P\big[A^{\mathrm{TS}}(y)=a\big].
--   $$
--
--   At long horizons, therefore, IRS.FH explores like Thompson sampling. Together with single-period optimality (Remark 5), this shows that IRS.FH moves smoothly from exploration to exploitation as the horizon shrinks.
--
--   **Formalization Note** The policies are `fhPol` and `tsPol` from the shared setting file. `tsPol` does not depend on the horizon, which is fixed to $1$ in the statement.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Proposition 1, eq. (55), p. 25; proof in Appendix D.2, p. 54

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem proposition_1_fh_action_tendsto {K : ℕ} [NeZero K] (M : NEFModel K) (L : ℝ)
    (sel : (Fin K → ℝ) → Fin K) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hsel : IsArgmaxSel sel) (hsel_meas : Measurable sel)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (hties : ∀ᵐ θ ∂(priorLaw M y), ∀ i j, i ≠ j → mu M i (θ i) ≠ mu M j (θ j)) (a : Fin K) :
    Filter.Tendsto (fun T => (fhPol M sel T y {a}).toReal) Filter.atTop
      (nhds ((tsPol M sel 1 y {a}).toReal)) := by sorry

end InfoRelaxTS.Gap
