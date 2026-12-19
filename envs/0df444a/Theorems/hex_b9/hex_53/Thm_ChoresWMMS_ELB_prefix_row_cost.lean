-- Prove2me | Theorems.hex_b9.hex_53.Thm_ChoresWMMS_ELB_prefix_row_cost
-- name    : ChoresWMMS.ELB.prefix_row_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:08:28.905784+00:00
-- url     : https://prove2.me/theorems/b95367c2-41d8-59c8-a9ab-ce2a5f3e157a
-- title:
--   Prefix cost $2-1/n_a+(\ell-a)$ in the instance $I_{t,K}$
-- statement:
--   Cost of a block prefix for one agent of the instance $I_{t,K}$.
--
--   In the lower-bound instance $I_{t,K}$, block $M_b$ has $n_b=2^b$ chores and an agent of group $a$ values each chore of block $b$ at $1/n_{\max(a,b)}$. Fix an agent $x$ of group $a$ and a block index $\ell$ with $a\le\ell<K$. Then the agent's cost for all chores of the first blocks $M_0,\dots,M_\ell$ is
--   $$
--   c_x\Big(\bigcup_{b\le \ell} M_b\Big)\;=\;2-\frac{1}{n_a}+(\ell-a).
--   $$
--
--   This is the cumulative-load formula of Nguyen, Elbassioni and Rothe: it gives the scaled load $C_j=a_i(\ell+2-1/n_i)$ in the proof of Lemma 5.5 and the row cost $2-1/n_i+j-i=t+1-1/n_i$ in the proof of Lemma 5.6.
--
--   **Formalization Note** Groups and blocks are 0-indexed (the root is group $0$), so the paper's group $i$ and stage $j=i+\ell$ correspond to $a=i-1$ and the prefix of blocks $\le j-1$. The cost of a bundle is the additive `Instance.cost`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5.2, proof of Lemma 5.5, p. 13 ('At stage j = i + ℓ, the cumulative scaled load is C_j = a_i(ℓ + 2 − 1/n_i)') and Section 5.3, proof of Lemma 5.6, p. 14 ('the selected row-i cost is 2 − 1/n_i + j − i = t + 1 − 1/n_i')

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem prefix_row_cost (t K : ℕ) (x : Node K) (ℓ : ℕ) (hℓ : ℓ < K) (hx : (x.1 : ℕ) ≤ ℓ) :
    (inst t K).cost x (univ.filter (fun h : Node K => (h.1 : ℕ) ≤ ℓ)) =
      2 - 1 / 2 ^ (x.1 : ℕ) + ((ℓ - (x.1 : ℕ) : ℕ) : ℝ) := by sorry

end ChoresWMMS.ELB
