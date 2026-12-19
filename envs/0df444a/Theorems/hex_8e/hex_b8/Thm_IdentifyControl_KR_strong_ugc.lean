-- Prove2me | Theorems.hex_8e.hex_b8.Thm_IdentifyControl_KR_strong_ugc
-- name    : IdentifyControl.KR.strong_ugc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:24:58.72633+00:00
-- url     : https://prove2.me/theorems/8eb8c1e3-3adc-5b57-a2ea-8af83d3a63e3
-- title:
--   Khot–Regev Theorem 3.2: UGC implies the Strong Unique Games Conjecture
-- statement:
--   The Unique Games Conjecture implies the Strong Unique Games Conjecture.
--
--   Assume the Unique Games Conjecture, in the form $\mathrm{UGC}$ used throughout this mission: for all $\eta,\gamma>0$ there is an alphabet size $N$ such that it is NP-hard (by Karp reductions) to distinguish Unique Games instances of value at least $1-\eta$ from instances of value at most $\gamma$. Then the Strong Unique Games Conjecture `IdentifyControl.KR.StrongUGC` holds: for all $\eta,r>0$ and every $t$, there is an alphabet size $N$ such that every $\mathrm{NP}$ language reduces in polynomial time to Unique Games instances with alphabet $[N]$ in which
--
--   1. members of the language have a labeling $\ell$ and a set $X'$ of at least $(1-\eta)|X|$ variables such that $\ell$ satisfies all constraints between variables of $X'$;
--   2. non-members have the property that for every $t$-labeling $L$ and every set $X'$ of at least $r|X|$ variables, some constraint between variables of $X'$ is not satisfied by $L$.
--
--   This is Theorem 3.2 of Khot and Regev ("Conjecture 2.2 implies Conjecture 3.1"), proved there by combining Lemmas 3.3, 3.4, 3.6 and 3.8. It is the hardness input of their Section 4 reduction to vertex cover.
--
--   **Formalization Note** The reduced instances have at least one variable and no constraint between a variable and itself (see `IdentifyControl_StrongUGC`). Both can be arranged after Lemma 3.8, whose pairing of parallel constraints can create such self-constraints. One way is to replace each variable by several copies, joining distinct copies, and to give every variable the union of the label sets of two of its copies.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 3, Theorem 3.2 with Conjecture 3.1 (p. 8), proved by Lemmas 3.3, 3.4, 3.6, 3.8 (pp. 8-12)

import Mathlib
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_e8.hex_e9.Def_IdentifyControl_StrongUGC

set_option autoImplicit false

namespace IdentifyControl.KR

theorem strong_ugc (hUGC : UGC) : StrongUGC := by sorry

end IdentifyControl.KR
