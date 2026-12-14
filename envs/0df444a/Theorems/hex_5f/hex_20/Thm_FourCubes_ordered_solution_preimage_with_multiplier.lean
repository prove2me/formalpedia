-- Prove2me | Theorems.hex_5f.hex_20.Thm_FourCubes_ordered_solution_preimage_with_multiplier
-- name    : FourCubes.ordered_solution_preimage_with_multiplier
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:41:33.943642+00:00
-- url     : https://prove2.me/theorems/5f20a5df-5182-56cd-ac0f-df8341e46328
-- title:
--   Exact four-cube preimage with scale equal to content in absolute value
-- statement:
--   Every integral ordered quadruple x with cube sum zero has an eleven-parameter tuple P with |P.k|=|content(x)| such that one of formula(P) and its two cyclic rotations equals x.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/Coverage.lean#L117-L147

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Theorems.hex_a3.hex_46.Thm_FourCubes_Quadruple_content_pos
import Theorems.hex_c1.hex_56.Thm_FourCubes_Recovery_exists_cubic_direction_minimum
import Theorems.hex_c4.hex_9a.Thm_FourCubes_Recovery_exists_lift_minimum

set_option autoImplicit false

namespace FourCubes
namespace Quadruple













end Quadruple

namespace Recovery









end Recovery

/-- Every ordered integer solution is reached by the single eleven-parameter
polynomial map, in one of its three fixed cyclic output orders. -/
theorem ordered_solution_preimage_with_multiplier (x : Quadruple ℤ) (hx : x.cubeSum=0) :
    ∃ P : Parameters ℤ, P.k.natAbs = x.content.natAbs ∧
      (formula P=x ∨ (formula P).rotate=x ∨ (formula P).rotate.rotate=x) := by sorry









end FourCubes
