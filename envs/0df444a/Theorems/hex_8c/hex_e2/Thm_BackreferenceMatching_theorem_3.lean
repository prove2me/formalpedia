-- Prove2me | Theorems.hex_8c.hex_e2.Thm_BackreferenceMatching_theorem_3
-- name    : BackreferenceMatching.theorem_3
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:14:20.987824+00:00
-- url     : https://prove2.me/theorems/8ce2a1da-a854-51f1-9df3-5b56c49dba98
-- title:
--   Theorem 3. Hardness parameterized by expression size
-- statement:
--   With both the expression $E$ and the word $w$ supplied as input, whole-word matching is $\mathrm{W}[2]$-hard when parameterized by $|E|$. The formal claim is a uniform, computable-parameter, fixed-parameter-time many-one reduction from $k$-Dominating Set, preserving yes and no answers.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289, Theorem 3 (§3.1). https://arxiv.org/html/2605.07289v1#Thmtheorem3

import Definitions.hex_67.hex_d4.Def_BackreferenceMatching_Hardness

namespace BackreferenceMatching

theorem theorem_3 : DominatingSetReduction := by
  sorry

end BackreferenceMatching
