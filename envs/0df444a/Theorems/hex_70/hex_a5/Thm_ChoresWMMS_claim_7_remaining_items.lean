-- Prove2me | Theorems.hex_70.hex_a5.Thm_ChoresWMMS_claim_7_remaining_items
-- name    : ChoresWMMS.claim_7_remaining_items
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:00:32.726989+00:00
-- url     : https://prove2.me/theorems/70a5533d-c86d-58ba-bd0e-8c3b8e3465de
-- title:
--   Claim 7: remaining items cost $<L_{r_2}w_{r_2}=\sum_{j<r_2}W_j\le\bar X_{r_2-1}+2W_{r_2-1}$
-- statement:
--   This formalizes the bound on the remaining items in the proof of Claim 7 (Section 4.2, p. 14): "For the remaining items in $S_1$, each item has cost less than $w_{r_2}$, and the number of such items is less than $L_{r_2}$. Therefore, the total cost of these items is less than
--   $$
--   L_{r_2}\cdot w_{r_2}=W_1+\dots+W_{r_2-1}\le\bar X_{r_2-1}+2W_{r_2-1}\text{''}.
--   $$
--
--   Let the groups have positive weights $w_q$, sizes $n_q$, totals $W_q=n_qw_q$, and thresholds $L_r=(W_1+\dots+W_{r-1})/w_r$. Fix a group index $2\le r\le k$ (the paper's $r_2$). Let $S$ be a set of items with $|S|<L_r$ whose assigned costs satisfy $c(e)\le w_r$. Let $X$ be a real number with $X\le W_{r-1}$ (the paper's $X_{r-1}$), and write
--   $$
--   \bar X=W_1+\dots+W_{r-2}-X .
--   $$
--   Then:
--
--   1. $\sum_{e\in S}c(e)<L_r\,w_r$;
--   2. $L_r\,w_r=W_1+\dots+W_{r-1}$;
--   3. $W_1+\dots+W_{r-1}\le\bar X+2W_{r-1}$.
--
--   Together these give the paper's chain $\sum_{e\in S}c(e)<L_rw_r=W_1+\dots+W_{r-1}\le\bar X_{r-1}+2W_{r-1}$. This is the bound $T\le\bar X_R+2W_R$ used in `ChoresWMMS.claim_7_lambda_accounting`.
--
--   **Formalization Note** The paper's "less than $w_{r_2}$" is relaxed to $\le w_{r_2}$; the strict conclusion still follows from $|S|<L_r$. $\bar X$ is written out as $\sum_{j\in[1,r-1)}W_j-X$. Only positivity of the weights (`I.Valid`) is assumed.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 7, p. 14: 'For the remaining items in S_1, each item has cost less than w_{r2}, and the number of such items is less than L_{r2}. Therefore, the total cost of these items is less than L_{r2} w_{r2} = W_1 + ... + W_{r2-1} <= Xbar_{r2-1} + 2W_{r2-1}.'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_7_remaining_items {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hv : I.Valid)
    (r : ℕ) (hr2 : 2 ≤ r) (hrk : r ≤ numGroups I) (S : Finset (Fin m)) (c : Fin m → ℝ)
    (hc : ∀ e ∈ S, c e ≤ groupWeight I r) (hS : (S.card : ℝ) < threshold I r) (X : ℝ)
    (hX : X ≤ groupTotal I (r - 1)) :
    ∑ e ∈ S, c e < threshold I r * groupWeight I r ∧
    threshold I r * groupWeight I r = ∑ j ∈ Ico 1 r, groupTotal I j ∧
    ∑ j ∈ Ico 1 r, groupTotal I j ≤
      (∑ j ∈ Ico 1 (r - 1), groupTotal I j - X) + 2 * groupTotal I (r - 1) := by sorry

end ChoresWMMS
