-- Prove2me | Theorems.hex_bd.hex_0f.Thm_Kyprianou_Ch06_WorkerA_compoundPoissonRationalSkeletonInjective
-- name    : Kyprianou.Ch06.WorkerA.compoundPoissonRationalSkeletonInjective
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:26:29.632159+00:00
-- url     : https://prove2.me/theorems/bd0ff7a7-8e66-5c33-b869-a4db5b74699e
-- title:
--   Rational observations uniquely identify nonzero compound Poisson jump times and marks
-- statement:
--   Two piecewise constant paths with positive strictly increasing divergent arrival sequences and nonzero marks which agree at every nonnegative rational time have equal arrival and mark sequences.
-- source:
--   Kyprianou (2006), Corollary 6.6; deterministic reconstruction.

import Theorems.hex_64.hex_a7.Thm_levy_foundations_jumpCountLtIff
import Definitions.hex_c3.hex_4d.Def_levy_foundations_piecewisePath
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
open Filter Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.compoundPoissonRationalSkeletonInjective (T U Y Z : Nat → Real)
    (hT : StrictMono T) (hU : StrictMono U)
    (hTop : Tendsto T atTop atTop) (hUtop : Tendsto U atTop atTop)
    (hT0 : 0 < T 0) (hU0 : 0 < U 0)
    (hY : ∀ j, Y j ≠ 0) (hZ : ∀ j, Z j ≠ 0)
    (he : ∀ q : ℚ, 0 ≤ (q : Real) →
      LevyFoundations.piecewisePath 0 0 T Y (q : Real) =
        LevyFoundations.piecewisePath 0 0 U Z (q : Real)) :
    T = U ∧ Y = Z := by
  sorry
