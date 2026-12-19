-- Prove2me | Theorems.hex_8c.hex_71.Thm_IdentifyControl_KR_ugc_loopless
-- name    : IdentifyControl.KR.ugc_loopless
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:22:56.768054+00:00
-- url     : https://prove2.me/theorems/8c711a91-a939-5fdd-a50f-8fdaf90764e4
-- title:
--   UGC implies the loopless Unique Games Conjecture
-- statement:
--   The Unique Games Conjecture implies its loopless form.
--
--   Assume the Unique Games Conjecture in the form `UGC`: for all $\eta,\gamma>0$ there is an alphabet size $N$ such that every $\mathsf{NP}$ language reduces in polynomial time to Unique Games instances with alphabet $[N]$, members to value at least $1-\eta$ and non-members to value at most $\gamma$. Then the same holds with instances that have a positive alphabet size, at least one constraint and no constraint $(u,u,\pi)$ from a variable to itself (`UGCLoopless`).
--
--   Khot and Regev (Section 3) start their transformations from unique label cover instances whose constraints join two distinct variables. In the mission's `UGC`, constraints $(u,u,\pi)$ are allowed; such a unary constraint asks for a fixed point of $\pi$, and no bipartite cover can simulate it. A unary constraint at $u$ depends only on the label of $u$, so the largest number of unary constraints satisfiable together is computable exactly. When unary constraints are the majority they decide the instance; otherwise they can be dropped at a loss of a factor $2$ in $\eta$ and $\gamma$.
--
--   **Formalization Note** The statement includes $N>0$ and at least one constraint, which the source assumes implicitly.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 2.3 (Conjecture 2.2) and Section 3 (unique label cover instances); mission definition UGC

import Mathlib
import Definitions.hex_90.hex_c4.Def_IdentifyControl_UGCLoopless

set_option autoImplicit false

namespace IdentifyControl.KR

theorem ugc_loopless (hUGC : UGC) : UGCLoopless := by sorry

end IdentifyControl.KR
