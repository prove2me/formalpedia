-- Prove2me | Theorems.hex_b8.hex_93.Thm_PoincareFormalization_isZero_singularHomology_ulift_iff
-- name    : PoincareFormalization.isZero_singularHomology_ulift_iff
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-14T03:51:01.518926+00:00
-- url     : https://prove2.me/theorems/b89338ee-f7a9-5ffa-9435-cf80545f9e54
-- title:
--   Universe invariance of vanishing for singular homology in positive degrees
-- statement:
--   Let $R$ be a ring and $X$ be a topological space (both in universe $0$), let $u$ be any universe level, and let $n \ge 1$ be a positive integer. Write $\mathrm{ULift}_u(X)$ and $\mathrm{ULift}_u(R)$ for the universe-$u$ lifts of $X$ and $R$ with their induced topological and ring structures. Then the $n$-th singular homology module of $\mathrm{ULift}_u(X)$ with coefficients in $\mathrm{ULift}_u(R)$ vanishes if and only if the $n$-th singular homology module of $X$ with coefficients in $R$ vanishes:
--
--   $$H_n\!\big(\mathrm{ULift}_u(X);\; \mathrm{ULift}_u(R)\big) = 0 \;\iff\; H_n(X;\; R) = 0.$$
--
--   Because the standard topological $k$-simplex $\Delta^k \subseteq \mathbb{R}^{k + 1}$ depends only on $k$ and not on the ambient universe of the target space, singular chains on $\mathrm{ULift}_u(X)$ with coefficients in $\mathrm{ULift}_u(R)$ are canonically isomorphic to singular chains on $X$ with coefficients in $R$. This allows universe-$0$ homology calculations (such as the homology of standard spheres $S^n$) to be transported cleanly to universe-polymorphic homotopy equivalences.
--
--   **Formalization Note** Singular homology in universe $v$ with coefficients in a ring $S : \mathrm{Type}\; v$ is `((singularHomologyFunctor (ModuleCat.{v} S) n).obj (ModuleCat.of S S)).obj (TopCat.of Y)`.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press, 2002 (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 2.1, p. 108 (definition of the singular chain complex C_n(X) from maps of the standard n-simplex Delta^n into X) and Section 2.2, p. 153 (singular homology with coefficients in R).

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Ring.ULift

set_option autoImplicit false

open CategoryTheory Limits AlgebraicTopology

namespace PoincareFormalization

theorem isZero_singularHomology_ulift_iff.{u}
    (R : Type) [Ring R] (n : ℕ) (hn : 1 ≤ n) (X : Type) [TopologicalSpace X] :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} R)) n).obj
      (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).obj (TopCat.of (ULift.{u} X))) ↔
    IsZero (((singularHomologyFunctor (ModuleCat.{0} R) n).obj
      (ModuleCat.of R R)).obj (TopCat.of X)) := by
  sorry

end PoincareFormalization
