-- Prove2me | Theorems.hex_85.hex_5a.Thm_InfoRelaxTS_Gap_proposition_1_vz_action_tendsto
-- name    : InfoRelaxTS.Gap.proposition_1_vz_action_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:53:45.358221+00:00
-- url     : https://prove2.me/theorems/855ad460-e384-5e33-a695-d5aeb460b7ff
-- title:
--   Proposition 1 (56): IRS.V-Zero's action law converges to Thompson sampling's
-- statement:
--   This is the second half, eq. (56), of Proposition 1 (asymptotic behavior) of Min, Maglaras and Moallemi, in the conjugate natural-exponential-family setting of Theorem 3.
--
--   Consider $K$ arms with natural-exponential-family rewards whose log-partition functions are $C^2$ with $A_b''\le L$, and a belief $y$ under which every arm's conjugate prior is proper. Assume that the mean rewards of distinct arms differ almost surely under the prior:
--   $$
--   \mu_i(\theta_i)\ne\mu_j(\theta_j)\quad\text{for all } i\ne j,\ \text{almost surely}.
--   $$
--   Let $A^{\mathrm{IRS.V\text{-}Zero}}(T,y)$ be the action of IRS.V-Zero at remaining horizon $T$. It draws $\tilde\omega\sim\mathcal I(y)$ and computes an optimal allocation
--   $$
--   \tilde n^*\in\arg\max_{n\in\mathcal N_T}\sum_a\sum_{i<n_a}\hat\mu_{a,i}(\tilde\omega),
--   $$
--   using any measurable optimal selector, then plays an arm with the most allocated pulls, using any measurable argmax tie-break. Let $A^{\mathrm{TS}}(y)$ be the action of Thompson sampling with the same tie-break. Then for every arm $a$,
--   $$
--   \lim_{T\to\infty}\mathbb P\big[A^{\mathrm{IRS.V\text{-}Zero}}(T,y)=a\big]=\mathbb P\big[A^{\mathrm{TS}}(y)=a\big].
--   $$
--
--   At long horizons IRS.V-Zero therefore explores like Thompson sampling. Together with single-period optimality (Remark 5), this describes its smooth transition from exploration to exploitation.
--
--   **Formalization Note** The policies are `vzPol` and `tsPol` from the shared setting file. `tsPol` does not depend on the horizon, which is fixed to $1$ in the statement.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Proposition 1, eq. (56), p. 25; proof in Appendix D.2, eqs. (113)-(123), pp. 54-56

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem proposition_1_vz_action_tendsto {K : ℕ} [NeZero K] (M : NEFModel K) (L : ℝ)
    (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ)) (sel : (Fin K → ℝ) → Fin K)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hsel : IsArgmaxSel sel) (hsel_meas : Measurable sel)
    (hasel : IsOptAllocSel asel) (hasel_meas : ∀ T', Measurable (asel T'))
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (hties : ∀ᵐ θ ∂(priorLaw M y), ∀ i j, i ≠ j → mu M i (θ i) ≠ mu M j (θ j)) (a : Fin K) :
    Filter.Tendsto (fun T => (vzPol M asel sel T y {a}).toReal) Filter.atTop
      (nhds ((tsPol M sel 1 y {a}).toReal)) := by sorry

end InfoRelaxTS.Gap
