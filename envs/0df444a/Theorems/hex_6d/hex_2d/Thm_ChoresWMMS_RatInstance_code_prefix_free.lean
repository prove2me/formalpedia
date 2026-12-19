-- Prove2me | Theorems.hex_6d.hex_2d.Thm_ChoresWMMS_RatInstance_code_prefix_free
-- name    : ChoresWMMS.RatInstance.code_prefix_free
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:28:17.605148+00:00
-- url     : https://prove2.me/theorems/6d2d2991-4edf-5063-a93e-5e4e16b3f626
-- title:
--   The instance code $\langle I\rangle$ is prefix-free: $\langle I\rangle s=\langle J\rangle t\Rightarrow I=J,\ s=t$
-- statement:
--   The binary code of a rational instance is self-delimiting.
--
--   For rational instances $I,J$ (agents, items, rational weights and costs) and bit strings $s,t$:
--   $$
--   \langle I\rangle\,s=\langle J\rangle\,t\quad\Longrightarrow\quad I=J\ \text{ and }\ s=t .
--   $$
--   Here $\langle I\rangle$ is `RatInstance.code`: the number of agents, the number of items, the weights, then the costs row by row, each in the self-delimiting codes `encNat` / `encRat`.
--
--   The input of the polynomial-time algorithm of Theorem 2 is $\langle I\rangle\langle\alpha\rangle$, and the intermediate strings of its decomposition have the form $\langle I\rangle\langle\alpha\rangle\langle\mu_1\rangle\cdots$ or $\langle I\rangle\langle T_1\rangle\cdots$. This lemma says that the instance, and everything appended after it, can be read off uniquely. The statements about those machines therefore specify their behaviour on well-defined inputs.
-- source:
--   arXiv:2510.06581v2, Theorem 2 (p. 8) and Appendix A.2 (pp. 29-30): inputs of the polynomial-time algorithm; encoding fixed in the platform definition ChoresWMMS_Complexity.

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS.RatInstance

theorem code_prefix_free (I J : RatInstance) (s t : List Bool) (h : I.code ++ s = J.code ++ t) :
    I = J ∧ s = t := by sorry

end ChoresWMMS.RatInstance
