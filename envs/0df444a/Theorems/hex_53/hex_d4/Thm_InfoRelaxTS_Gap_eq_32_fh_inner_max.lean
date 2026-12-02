-- Prove2me | Theorems.hex_53.hex_d4.Thm_InfoRelaxTS_Gap_eq_32_fh_inner_max
-- name    : InfoRelaxTS.Gap.eq_32_fh_inner_max
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:19:53.270135+00:00
-- url     : https://prove2.me/theorems/53d47101-6375-5c4e-bbe8-609e8620961f
-- title:
--   Eq. (32): IRS.FH inner problem $=T\max_a\hat\mu_{a,T-1}$
-- statement:
--   This is equation (32) of Min, Maglaras and Moallemi: the inner problem of IRS.FH is solved by always pulling the arm with the largest $\hat\mu_{a,T-1}$.
--
--   Fix an outcome $\omega$ and write $m_{a,i}=\hat\mu_{a,i}(\omega)$. Under the penalty $z^{\mathrm{IRS.FH}}$, the payoff of action $a_t$ at any time is $\hat\mu_{a_t,T-1}(\omega)$, so
--
--   $$
--   \max_{a_{1:T}\in\mathcal A^T}\ \sum_{t=1}^{T}\hat\mu_{a_t,T-1}(\omega)\;=\;T\times\max_{a\in\mathcal A}\hat\mu_{a,T-1}(\omega).
--   $$
--
--   Taking expectations gives the closed form (33), $W^{\mathrm{IRS.FH}}(T,y)=\mathbb E_y[T\times\max_a\hat\mu_{a,T-1}]$, of the IRS.FH performance bound.
--
--   **Formalization Note** The identity is stated for an arbitrary payoff array $m$, so it holds for every outcome. `payFH` and `maxArm` are from `Def_InfoRelaxTS_Gap_Setting`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Section 3.2, p. 17, eq. (32)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem eq_32_fh_inner_max {K : ℕ} [NeZero K] (T : ℕ) (m : Fin K → ℕ → ℝ) :
    (Finset.univ : Finset (Fin T → Fin K)).sup' Finset.univ_nonempty
        (fun s => ∑ t, payFH m s t) =
      T * maxArm (fun a => m a (T - 1)) := by sorry

end InfoRelaxTS.Gap
