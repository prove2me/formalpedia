-- Prove2me | Theorems.hex_c7.hex_d5.Thm_AgnosticTNS_Aux_R619_tree_degree_ge_two
-- name    : AgnosticTNS.Aux.R619.tree_degree_ge_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:51:32.592311+00:00
-- url     : https://prove2.me/theorems/c7d5e5ce-6e22-5267-a160-ff5a96690b03
-- title:
--   Trees on $m\ge3$ vertices have $\max\{2,\Delta\}=\Delta$ (Remark 6.19)
-- statement:
--   This is the simplification stated at the end of Remark 6.19 of Caro–McHugh–Strelchuk (choosing between the MPS and TTN reductions).
--
--   Let $\hat T$ be a tree on $m\ge3$ vertices (the decomposition tree after removing empty bags), with maximum degree $\Delta(\hat T)$. Then $\Delta(\hat T)\ge2$, hence
--   $$
--   \max\{2,\Delta(\hat T)\}=\Delta(\hat T),
--   $$
--   and consequently, for all $d,\chi,k$,
--   $$
--   (d\chi)^{k\max\{2,\Delta(\hat T)\}}=(d\chi)^{k\Delta(\hat T)} .
--   $$
--
--   This is why, when $m\ge3$, the second term $(d\chi)^{k\max\{2,\Delta(\hat T)\}}$ in the combined copy bound (6.57) can be replaced by $(d\chi)^{k\Delta(\hat T)}$.
--
--   **Formalization Note** The degree is Mathlib's `SimpleGraph.maxDegree` (with classical decidability).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 6.19 (Choosing between the two reductions), Eq. (6.57), p.61

import Mathlib
open Classical

namespace AgnosticTNS.Aux.R619

theorem tree_degree_ge_two (m : ℕ) (T : SimpleGraph (Fin m)) (hm : 3 ≤ m) (hT : T.IsTree) :
    2 ≤ T.maxDegree ∧ max 2 T.maxDegree = T.maxDegree ∧
      ∀ d χ k : ℕ, (d * χ) ^ (k * max 2 T.maxDegree) = (d * χ) ^ (k * T.maxDegree) := by sorry

end AgnosticTNS.Aux.R619
