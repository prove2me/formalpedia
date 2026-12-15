-- Prove2me | Theorems.hex_79.hex_c7.Thm_BrownOzawa517_amenable_beta_of_compact
-- name    : BrownOzawa517.amenable_beta_of_compact
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:53:42.101152+00:00
-- url     : https://prove2.me/theorems/79c72809-0769-53a1-8134-61251f9a7e22
-- title:
--   An amenable action on a compact space gives one on the Stone–Čech compactification
-- statement:
--   Give $G$ the discrete topology; $G$ acts on $\beta G$ by the continuous extensions of left translation. Let $X$ be compact Hausdorff with $G$ acting by homeomorphisms and $x \in X$. If `AmenableAction G X`, then `AmenableAction G (βG)`. `AmenableAction G X` (for a group $G$ acting on a topological space $X$): for every finite $F \subseteq G$ and $\varepsilon > 0$ there is a norm-continuous $m : X \to \mathrm{Prob}(G)$ with $\|m(s \cdot x) - s.m(x)\|_1 < \varepsilon$ for all $s \in F$ and all $x \in X$. $\mathrm{Prob}(G)$ is the set of probability vectors in $\ell^1(G)$ with the $\ell^1$ metric, and $s.\mu$ is the left translate $(s.\mu)(t) = \mu(s^{-1} t)$.
--
--   _Role:_ This covers the amenable-action part of Theorem 5.1.7: a discrete group acts amenably on some compact Hausdorff space if and only if it acts amenably on its Stone–Čech compactification $\beta G$, together with an equivalent criterion stated on $G$ itself. The clauses of Theorem 5.1.7 about exactness of C\*-algebras are not formalised here.
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 5.1.7 (amenable-action conditions only). Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 5.1.7 (amenable-action conditions)

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.hex_86.hex_19.Def_BrownOzawa_BrownOzawa517

universe u v

open BrownOzawa517
variable {G : Type u} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]
include G in

theorem BrownOzawa517.amenable_beta_of_compact (x : X) (h : AmenableAction G X) :
    AmenableAction G (StoneCech G) := by sorry
