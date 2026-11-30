-- Prove2me | Theorems.hex_55.hex_e1.Thm_AgnosticTNS_Aux_A7_path_leafBranching_eq_one
-- name    : AgnosticTNS.Aux.A7.path_leafBranching_eq_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:50:58.506278+00:00
-- url     : https://prove2.me/theorems/55e1ec5c-28c5-54dc-9fea-3290b6395360
-- title:
--   Paths rooted at an endpoint have branching $b=1$ (Remark A.7)
-- statement:
--   This is the combinatorial content of Remark A.7 of Caro–McHugh–Strelchuk (relation of the TTN learner to the MPS learner).
--
--   Let $T$ be a tree on $n\ge2$ vertices in which every vertex has degree at most $2$; these are exactly the paths $P_n$. Root $T$ at a leaf $\ell$, and let the children of a vertex $v$ be its neighbours $u$ with $\operatorname{dist}(\ell,u)=\operatorname{dist}(\ell,v)+1$. Let $b$ be the maximum number of children of a vertex, minimised over the choice of leaf (the branching parameter of Corollary 5.1). Then
--   $$
--   b=1 .
--   $$
--
--   Equivalently, the endpoint rooting of a path chosen by Algorithm 6 has branching $b=1$, so every tomography call acts on at most $\kappa+1$ qudits and the copy bound of the TTN learner specialises to the sequential MPS bound (A.78) of Theorem 4.9.
--
--   **Formalization Note** $b$ is the platform definition `AgnosticTNS.leafBranching`. The remark assumes $n\ge3$; the statement also holds for $n=2$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Appendix A.2, Remark A.7, Eq. (A.78), p.76

import Mathlib
import Definitions.hex_22.hex_7a.Def_AgnosticTNS_leafBranching
open Classical
open AgnosticTNS

namespace AgnosticTNS.Aux.A7

theorem path_leafBranching_eq_one (n : ℕ) (T : SimpleGraph (Fin n)) (hn : 2 ≤ n) (hT : T.IsTree)
    (hdeg : ∀ v, T.degree v ≤ 2) : leafBranching T = 1 := by sorry

end AgnosticTNS.Aux.A7
