-- Prove2me | Theorems.hex_cf.hex_c4.Thm_WeilConjectures_PoincareDuality_OpenDivisors_boundaryPoint
-- name    : WeilConjectures.PoincareDuality.OpenDivisors.boundaryPoint
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:22:37.165505+00:00
-- url     : https://prove2.me/theorems/cfc4c99d-9772-5beb-b130-13915452836a
-- title:
--   A nonempty boundary has a point outside the open
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. If $U$ and $Z$ are nonempty, some $K$-point of $X$ is not in $U$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_05.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisors

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.OpenDivisors
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i]

theorem WeilConjectures.PoincareDuality.OpenDivisors.boundaryPoint [Nonempty (openCompl i).toScheme] [Nonempty Z] :
    ∃ x : Points c, ∀ u, point c (jCompl i) u ≠ x := by sorry
