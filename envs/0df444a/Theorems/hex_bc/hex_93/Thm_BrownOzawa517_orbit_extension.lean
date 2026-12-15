-- Prove2me | Theorems.hex_bc.hex_93.Thm_BrownOzawa517_orbit_extension
-- name    : BrownOzawa517.orbit_extension
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:53:45.482471+00:00
-- url     : https://prove2.me/theorems/bc937739-1103-5f42-ade3-a8135104d375
-- title:
--   Orbit maps extend uniquely to the Stone–Čech compactification
-- statement:
--   Give $G$ the discrete topology; $G$ acts on $\beta G$ by the continuous extensions of left translation. Let $X$ be compact Hausdorff with $G$ acting by homeomorphisms, and $x \in X$. Then there is exactly one continuous $f : \beta G \to X$ with $f(t) = t \cdot x$ for $t \in G$ and $f(s \cdot p) = s \cdot f(p)$ for all $s \in G$, $p \in \beta G$.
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

theorem BrownOzawa517.orbit_extension (x : X) :
    ∃! f : StoneCech G → X, Continuous f ∧ (∀ t, f (stoneCechUnit t) = t • x) ∧
      ∀ s : G, ∀ p, f (s • p) = s • f p := by sorry
