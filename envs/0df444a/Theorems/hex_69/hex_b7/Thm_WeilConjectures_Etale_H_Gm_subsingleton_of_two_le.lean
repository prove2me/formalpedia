-- Prove2me | Theorems.hex_69.hex_b7.Thm_WeilConjectures_Etale_H_Gm_subsingleton_of_two_le
-- name    : WeilConjectures.Etale.H_Gm_subsingleton_of_two_le
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:37.530951+00:00
-- url     : https://prove2.me/theorems/69b7addf-b766-51d8-805e-5b86f53e207f
-- title:
--   $H^q(X,\mathbb G_m)=0$ for $q\ge 2$ on a smooth curve over an algebraically closed field
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed. Assume $X$ quasi-compact and that $K(X)$ carries a $k(T)$-algebra structure for which it is finite-dimensional. Then $H^{n+2}(X_{ét},\mathbb G_m)=0$ for every $n\ge 0$. No properness is assumed.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Lemma 5.2 ($H^i(X,\mathbb G_m)=0$ for $i\ge 2$ on a smooth curve over an algebraically closed field), p. 54 (PDF p. 70). Also Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.5 (tag 03RM): $H^q_{ét}(X,\mathbb G_m)=0$ for $q\ge 2$ for a smooth curve over an algebraically closed field, p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
variable [CompactSpace X] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]
include c

theorem WeilConjectures.Etale.H_Gm_subsingleton_of_two_le (n : ℕ) : Subsingleton ((Gm X).H (n + 2)) := by sorry
