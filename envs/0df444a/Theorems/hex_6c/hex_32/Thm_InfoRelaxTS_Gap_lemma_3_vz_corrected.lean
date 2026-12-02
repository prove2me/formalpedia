-- Prove2me | Theorems.hex_6c.hex_32.Thm_InfoRelaxTS_Gap_lemma_3_vz_corrected
-- name    : InfoRelaxTS.Gap.lemma_3_vz_corrected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:49:33.559803+00:00
-- url     : https://prove2.me/theorems/6c32f5bf-9e2f-5c4f-bc5f-569c2b74e6d9
-- title:
--   Lemma 3(3), corrected: V-Zero suboptimality is incurred only by unused actions
-- statement:
--   This is the IRS.V-Zero case of Lemma 3 (eq. (190)) of Min, Maglaras and Moallemi, in the form in which its proof actually establishes it: the instantaneous suboptimality of an action is incurred only when the optimal allocation does not use that action.
--
--   Fix a belief $y$, an outcome $\omega$, and a remaining horizon of $n+1$ pulls. Write $\hat\mu_{a,i}=\hat\mu_{a,i}(\omega)$ for the posterior mean of arm $a$ after its first $i$ rewards in $\omega$, and for an allocation $N=(N_1,\dots,N_K)$ with $\sum_a N_a=n+1$ let
--   $$
--   S(N)=\sum_{a=1}^K\sum_{i=0}^{N_a-1}\hat\mu_{a,i}
--   $$
--   be its payoff. Let $N^*$ be an optimal allocation (any tie-breaking), and let $a^*$ be an arm with the most pulls in $N^*$ (any tie-breaking); this is the action IRS.V-Zero plays in world $\omega$. Then for every arm $b$ there is an allocation $N$ of $n+1$ pulls with $N_b\ge1$ such that
--   $$
--   S(N^*)-S(N)\;\le\;\begin{cases}\displaystyle\max_{0\le k\le n}\hat\mu_{a^*,k}-\hat\mu_{b,0}, & N^*_b=0,\\[4pt] 0, & N^*_b\ge 1.\end{cases}
--   $$
--   Equivalently, the inner value $Q^{\mathrm{in}}(b)$ of first pulling $b$ satisfies $Q^{\mathrm{in}}(a^*)-Q^{\mathrm{in}}(b)\le \mathbf 1\{N^*_b=0\}\big(\max_{0\le k\le n}\hat\mu_{a^*,k}-\hat\mu_{b,0}\big)$.
--
--   Compared with (190) as printed, the indicator $\mathbf 1\{N^*_b=0\}$ is needed: when $b\ne a^*$ is used by $N^*$, the suboptimality is $0$ while $\max_k\hat\mu_{a^*,k}-\hat\mu_{b,0}$ can be negative. This pointwise bound is the input to the per-step analysis of IRS.V-Zero in the proof of (62).
--
--   **Formalization Note** $\hat\mu_{a,i}(\omega)$ is `muHat M y a i ω`; the optimal allocation is `asel (n+1) m` for an optimal-allocation selector, and $a^*$ is `sel` applied to the pull counts. The witness allocation $N$ for $N^*_b=0$ moves one pull from $a^*$ to $b$.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.4, Lemma 3(3), eq. (190)-(192), pp. 63-64

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem lemma_3_vz_corrected {K : ℕ} [NeZero K] (M : NEFModel K)
    (sel : (Fin K → ℝ) → Fin K) (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ))
    (hsel : IsArgmaxSel sel) (hasel : IsOptAllocSel asel)
    (y : Fin K → ℝ × ℝ) (ω : Outcome K) (n : ℕ) (b : Fin K) :
    ∃ N ∈ allocSet K (n + 1), 1 ≤ N b ∧
      allocPayoff (fun a i => muHat M y a i ω) (asel (n + 1) (fun a i => muHat M y a i ω)) -
          allocPayoff (fun a i => muHat M y a i ω) N ≤
        if asel (n + 1) (fun a i => muHat M y a i ω) b = 0 then
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
              (fun k => muHat M y (sel (fun a =>
                ((asel (n + 1) (fun a i => muHat M y a i ω) a : ℕ) : ℝ))) k ω) -
            muHat M y b 0 ω
        else 0 := by sorry

end InfoRelaxTS.Gap
