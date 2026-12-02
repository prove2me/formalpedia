-- Prove2me | Theorems.hex_a0.hex_d7.Thm_InfoRelaxTS_Gap_eq_37_vz_inner_allocation
-- name    : InfoRelaxTS.Gap.eq_37_vz_inner_allocation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:19:53.213481+00:00
-- url     : https://prove2.me/theorems/a0d783c3-2041-5b3d-b0c5-781414e4e028
-- title:
--   Eq. (37): IRS.V-Zero inner problem $=\max_{n\in\mathcal N_T}\sum_a S_{a,n_a}$
-- statement:
--   This is equation (37) of Min, Maglaras and Moallemi: the inner problem of IRS.V-Zero is an allocation problem.
--
--   Fix an outcome $\omega$ and write $m_{a,i}=\hat\mu_{a,i}(\omega)$ for the posterior predictive mean of arm $a$ after its first $i$ rewards. Under the penalty $z^{\mathrm{IRS.V\text{-}Zero}}$, the payoff of the action $a_t$ at time $t$ is $m_{a_t,\,n_{t-1}(a_{1:t-1},a_t)}$ (36), where $n_{t-1}(a_{1:t-1},a)$ is the number of earlier pulls of $a$. Let $S_{a,n}=\sum_{i=1}^{n}m_{a,i-1}$ and $\mathcal N_T=\{(n_1,\dots,n_K)\in\mathbb N_0^K:\sum_a n_a=T\}$. Then
--
--   $$
--   \max_{a_{1:T}\in\mathcal A^T}\ \sum_{t=1}^{T} m_{a_t,\,n_{t-1}(a_{1:t-1},a_t)}\;=\;\max_{n\in\mathcal N_T}\ \sum_{a=1}^{K}S_{a,n_a}.
--   $$
--
--   The total payoff of a sequence depends only on how many times each arm is pulled, not on the order of the pulls, and every allocation in $\mathcal N_T$ is realized by some sequence. Hence solving the inner problem amounts to finding an optimal allocation, which is how $W^{\mathrm{IRS.V\text{-}Zero}}$ and the policy $\pi^{\mathrm{IRS.V\text{-}Zero}}$ are computed.
--
--   **Formalization Note** The identity is stated for an arbitrary payoff array $m:\mathcal A\times\mathbb N\to\mathbb R$, so it holds for every outcome $\omega$. Sequences are maps `Fin T → Fin K`, and `payVZ`, `allocSet` and `allocPayoff` are from `Def_InfoRelaxTS_Gap_Setting`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Section 3.3, p. 20, eqs. (36)-(37)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem eq_37_vz_inner_allocation {K : ℕ} [NeZero K] (T : ℕ) (m : Fin K → ℕ → ℝ) :
    (Finset.univ : Finset (Fin T → Fin K)).sup' Finset.univ_nonempty
        (fun s => ∑ t, payVZ m s t) =
      (allocSet K T).sup' (allocSet_nonempty T) (allocPayoff m) := by sorry

end InfoRelaxTS.Gap
