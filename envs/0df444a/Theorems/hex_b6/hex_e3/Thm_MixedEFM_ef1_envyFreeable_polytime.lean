-- Prove2me | Theorems.hex_b6.hex_e3.Thm_MixedEFM_ef1_envyFreeable_polytime
-- name    : MixedEFM.ef1_envyFreeable_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:11:40.157481+00:00
-- url     : https://prove2.me/theorems/b6e33040-9878-5675-8d79-81c765a92984
-- title:
--   Theorem 4.2 (computation) — an EF1 and envy-freeable allocation is computable in polynomial time
-- statement:
--   This is the algorithmic half of Theorem 4.2.
--
--   Consider instances with $n\ge 1$ agents, $m\ge 0$ indivisible items and rational item values $u_i(t)\in\mathbb Q$, encoded in binary (the numbers $n,m$ followed by the values in row-major order, each rational as a sign bit, its absolute numerator and its denominator). There is a single function on bit strings, computable by a one-tape Turing machine in time polynomial in the length of its input, that maps the code of every such instance to the code of an allocation (the owner of each item, in item order) which is both
--
--   1. **EF1**: for all agents $i,j$, either $u_i(A_i)\ge u_i(A_j)$ or some item $t\in A_i\cup A_j$ satisfies $u_i(A_i\setminus\{t\})\ge u_i(A_j\setminus\{t\})$; and
--   2. **envy-freeable**: some non-negative payments $p$ satisfy $u_i(A_i)+p_i\ge u_i(A_j)+p_j$ for all $i,j$.
--
--   That is, an EF1 and envy-freeable allocation of mixed goods and chores can be computed in polynomial time.
--
--   **Formalization Note** Polynomial time is `CookPvsNP.PolyTimeComputable` (Cook's one-tape machines, time $|x|^k+k$), and the codes are `RatInstance.code` and `RatInstance.allocationCode` from the mission's model file.
-- source:
--   Aziz, Lu, Mackenzie, Suzuki, Fair Division with Indivisible Goods, Chores, and Cake, arXiv:2511.04891v2, p. 12, Theorem 4.2 (second sentence)

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

namespace MixedEFM

theorem ef1_envyFreeable_polytime :
    RatInstance.HasPolytimeSelector (fun I A =>
      Fairness.EF1 I.toModel A ∧ Fairness.EnvyFreeable I.toModel A) := by sorry

end MixedEFM
