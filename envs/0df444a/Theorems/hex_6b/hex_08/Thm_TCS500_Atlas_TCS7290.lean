-- Prove2me | Theorems.hex_6b.hex_08.Thm_TCS500_Atlas_TCS7290
-- name    : TCS500.Atlas.TCS7290
-- status  : Proved
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:03.926888+00:00
-- url     : https://prove2.me/theorems/6b08115f-80b8-558f-991c-1b53cd753e0b
-- title:
--   Sunflower conjecture (TCS-7290)
-- statement:
--   For every integer $r\ge3$, does there exist a real constant $C_r\ge1$ such that, for every integer $k\ge1$, every finite set $X$, and every family $\mathcal F\subseteq\{S\subseteq X:|S|=k\}$,
--
--
--   $$
--
--   |\mathcal F|>C_r^k\quad\Longrightarrow\quad
--   \exists\text{ distinct }S_1,\ldots,S_r\in\mathcal F\ \exists K\subseteq X\ \forall i\ne j:\ S_i\cap S_j=K?
--
--   $$
--
--
--   The constant may depend on $r$ but not on the set size $k$, the ground set or the family. The conclusion is the existence of an ordinary $r$-sunflower.
--
--   A family here is a finite set of subsets, so identical members are not repeated. It is $k$-uniform when every member has exactly $k$ elements. There is no bound on the finite ground-set size $|X|$. An $r$-sunflower consists of $r$ pairwise distinct members whose pairwise intersections are all the same set $K$, called the core. For $r\ge3$, this core also equals the intersection of all selected members. Removing $K$ leaves pairwise disjoint petals. The core may be empty, in which case the selected sets are pairwise disjoint. For distinct equal-sized members their petals are nonempty.
--
--   The quantifier order is $\forall r\,\exists C_r\,\forall k,X,\mathcal F$. No single base independent of $r$ is requested. One may equivalently require an integer $C_r\ge2$, since a larger integer base preserves the upper bound. An eventual bound for all sufficiently large $k$, with the threshold depending on $r$, also yields the displayed all-$k$ formulation by enlarging $C_r$ to cover finitely many small sizes.
--
--   The classical sunflower lemma bounds the size of any sunflower-free $k$-uniform family by $k!(r-1)^k$, independently of its ground set. Consequently the largest such size $S_r(k)$ exists as a finite integer, even though the ground set is unrestricted. The conjecture is equivalently $S_r(k)\le C_r^k$ for all $k$. It does not ask for the exact value, a numerical estimate or constant-factor asymptotics of $S_r(k)$.
--
--   The source also states the conjecture for sets of size at most $k$. Padding every smaller set to size $k$ with fresh elements unique to that member preserves pairwise intersections and reduces that variant to the displayed one. This observation is not a claim about robust sunflowers: their probabilistic coverage requirement is stronger, and lower bounds for that stronger structure do not refute the ordinary conjecture.
--
--   There is no computational requirement on finding the sunflower or computing the constants. This is a quantified extremal-combinatorial proposition, so the numerical absolute-error convention does not replace it.
--
--   Give a complete mathematically correct Lean-checked proof of the displayed conjecture or its negation. An affirmative proof must establish a finite base for every fixed $r\ge3$. A negative proof must supply one fixed $r\ge3$ for which every candidate base $C\ge1$ admits a $k$-uniform family of more than $C^k$ members with no $r$-sunflower. Improving known superconstant bases, proving only the case of one petal count, or disproving a robust-sunflower variant does not decide the full statement.
-- source:
--   TCS-7290, Sunflower conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7290. Ryan Alweiss; Shachar Lovett; Kewen Wu; Jiapeng Zhang Improved bounds for the sunflower lemma, Definition 1.1, Conjecture 1.3, Theorem 1.4 and the distinction from robust sunflowers; arXiv manuscript, later Annals of Mathematics 2021. https://arxiv.org/abs/1908.08483. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Extremal.lean (TCS500.Full.D.sunflower).

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics

theorem TCS500.Atlas.TCS7290 :
    TCS500.Full.D.sunflower := by sorry
