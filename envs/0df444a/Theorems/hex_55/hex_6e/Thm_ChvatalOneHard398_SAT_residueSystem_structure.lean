-- Prove2me | Theorems.hex_55.hex_6e.Thm_ChvatalOneHard398_SAT_residueSystem_structure
-- name    : ChvatalOneHard398.SAT.residueSystem_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:17:39.282604+00:00
-- url     : https://prove2.me/theorems/556e997f-083d-53f6-9093-e14d9065dce0
-- title:
--   Structure of the residue formulation $X(p,h,H,D,t)$: validity, free variables and choice constraints
-- statement:
--   Let $a=(m,m',p,h,D,H,t)$ be valid parameters: $m,m'\ge 1$, $h\ge 1$, $D\ge 2$, pairwise coprime moduli $p_1,\dots,p_s\ge 2$ with $2^h\le \Pi=p_1\cdots p_s$, and $0\le H_{ij}<D$. Let $X=X(p,h,H,D,t)$ be the residue formulation of Section 5.3, built from the free variables $x_{i,j,a}$ ($1\le i\le m$, $1\le j\le s$, $0\le a<p_j$) by the residue gadgets of Lemma 20 and the output fixings.
--
--   Then:
--
--   1. $X$ is a valid functional system: every gate has at most three inputs, all of which are earlier variables, its truth table has the right shape, the choice sets are pairwise disjoint sets of free variables, and every fixed variable is a gate output;
--   2. the free variables of $X$ are exactly the $m\sum_j p_j$ variables $x_{i,j,a}$, the variable $x_{i,j,a}$ having index $i\sum_{j'}p_{j'}+\sum_{j'<j}p_{j'}+a$;
--   3. the choice constraints of $X$ are, in order, the sets $\{x_{i,j,a}:0\le a<p_j\}$ for $i=1,\dots,m$ and $j=1,\dots,s$; in particular $\sum_{a<p_j}x_{i,j,a}=1$ on $X$.
--
--   These structural facts are implicit in the construction; the proof of Proposition 24 uses them to apply Lemma 19(b) to $X$ and to treat the vectors $(x_{i,j,a})_a$ as points of a standard simplex.
--
--   **Formalization Note.** The construction is the executable `residueSystem`; items 2 and 3 are stated through the index map `freeID`.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf, Section 5.3, pp. 22–23 (construction of $X(p,h,H,D,t)$), used in the proof of Proposition 24, p. 25

import Mathlib
import Definitions.hex_d3.hex_71.Def_ChvatalOneHard398_SAT_Residue

namespace ChvatalOneHard398.SAT

theorem residueSystem_structure (a : Params) (ha : a.Valid) :
    (residueSystem a).model.Valid ∧
    (residueSystem a).model.free = a.m * a.p.sum ∧
    (residueSystem a).model.choices = (List.range a.m).flatMap (fun i =>
      (List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset)) := by sorry

end ChvatalOneHard398.SAT
