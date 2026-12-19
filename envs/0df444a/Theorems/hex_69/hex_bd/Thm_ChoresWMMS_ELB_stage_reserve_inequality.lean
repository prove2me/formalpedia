-- Prove2me | Theorems.hex_69.hex_bd.Thm_ChoresWMMS_ELB_stage_reserve_inequality
-- name    : ChoresWMMS.ELB.stage_reserve_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:09:58.016314+00:00
-- url     : https://prove2.me/theorems/69bd237f-66e2-5cc2-9040-5403a7fd1fd5
-- title:
--   Stage reserve inequality $C_j+(n_j-1)a_i/n_j<R_{j-1}$ (Lemma 5.5)
-- statement:
--   The reserve inequality that drives each greedy stage in the proof of Lemma 5.5.
--
--   Let $t\ge4$, $g=1+1/t$ and $q=g^{t-3}$. For every integer $\ell\ge0$, all integers $n_i,n_j\ge1$ and every $W>0$, write $a=qW$. Then
--   $$
--   a\Big(\ell+2-\frac1{n_i}\Big)+(n_j-1)\frac{a}{n_j}\;<\;t\,W\,g^{\ell},
--   $$
--   and, for the root group,
--   $$
--   q(\ell+2)+(n_j-1)\frac{q}{n_j}\;<\;t\,g^{\ell}.
--   $$
--
--   In the lower-bound instance $I_{t,K}$, take $W=W_i$ (the total weight of group $G_i$) and stage $j=i+\ell$. Then the right-hand side is the capacity $R_{j-1}$ of the groups before $G_j$, the first term is the cumulative scaled load $C_j$, and $(n_j-1)a/n_j$ is the reserve required by the batch-packing Lemma 5.4. So the inequality says that every stage of the staged packing can be completed integrally. The root inequality is the case $j=\ell+2$ of the root-group packing.
--
--   **Formalization Note** $q$ and $g$ are the definitions `ChoresWMMS.ELB.q` and `ChoresWMMS.ELB.g`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5.2, proof of Lemma 5.5, p. 13: 'R_{j−1} = tW_i g^ℓ ≥ a_i(ℓ + 3) > a_i(ℓ + 2 − 1/n_i) + (n_j − 1)a_i/n_j' and, for the root, 'R_{j−1} = tg^{j−2} ≥ q(j + 1) > qj + (n_j − 1)q/n_j', using Lemma 5.3 (eq. 27)

import Theorems.hex_64.hex_6d.Thm_ChoresWMMS_e_lb_geometric_capacity
import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem stage_reserve_inequality (t : ℕ) (ht : 4 ≤ t) (ℓ : ℕ) (n nj : ℕ) (hn : 1 ≤ n) (hnj : 1 ≤ nj) (W : ℝ)
    (hW : 0 < W) :
    q t * W * ((ℓ : ℝ) + 2 - 1 / (n : ℝ)) + ((nj : ℝ) - 1) * (q t * W / nj) < t * W * g t ^ ℓ ∧
    q t * ((ℓ : ℝ) + 2) + ((nj : ℝ) - 1) * (q t / nj) < t * g t ^ ℓ := by sorry

end ChoresWMMS.ELB
