-- Prove2me | Theorems.hex_c6.hex_db.Thm_FourCubes_Minimum_linear_intersection_missing_slot
-- name    : FourCubes.Minimum.linear_intersection_missing_slot
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:36:04.815424+00:00
-- url     : https://prove2.me/theorems/c6dbaecf-7dc1-5784-94d1-0584867e0df3
-- title:
--   Regularity forces a missing-slot linear coefficient to vanish
-- statement:
--   For an injective map of the test polynomial ring into a field, suppose a regular polynomial maps to a weighted monomial times the defined linear numerator divided by the product of all six exceptional variables. At a slot i whose exponent in the weighted monomial is zero, the corresponding base coefficient b_i must vanish.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumIntersection.lean#L62-L86

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Theorems.hex_01.hex_71.Thm_FourCubes_Minimum_missing_slot_forces_vanishing

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial








/-- Apply the missing-slot test to a homogeneous linear expression in the
fraction field that also comes from the original polynomial ring. -/
theorem linear_intersection_missing_slot {K F : Type*} [Field K] [Field F]
    (includePoly : MvPolynomial TestVariable K →+* F)
    (hinj : Function.Injective includePoly)
    (zCoeff : Fin 3 → K) (bCoeff : Fin 6 → K)
    (weight : Fin 6 → ℕ) (i : Fin 6) (hi : weight i = 0)
    (regular : MvPolynomial TestVariable K)
    (hregular : includePoly regular =
      includePoly ((∏ j : Fin 6, X (.inl j) ^ weight j) * linearNumerator zCoeff bCoeff) /
        includePoly (∏ j : Fin 6, X (.inl j))) :
    bCoeff i = 0 := by sorry






















































end FourCubes.Minimum
