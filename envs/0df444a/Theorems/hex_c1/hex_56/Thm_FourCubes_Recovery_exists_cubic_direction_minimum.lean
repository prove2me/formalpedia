-- Prove2me | Theorems.hex_c1.hex_56.Thm_FourCubes_Recovery_exists_cubic_direction_minimum
-- name    : FourCubes.Recovery.exists_cubic_direction_minimum
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T21:50:54.032674+00:00
-- url     : https://prove2.me/theorems/c156f5ca-60f7-53a5-820b-14f9e0d013f3
-- title:
--   Primitive cubic direction for a good-order four-cube solution
-- statement:
--   Let x be an integral quadruple with cube sum zero and GoodOrder. There is an integral triple v=(a,b,c) with h=a−b>0, 3 not dividing h and gcd(a,b,c)=1, such that (−x.y−x.w) times the auxiliary cubic of v equals h P(v) times x, where P(v)=a²+ab+b². The auxiliary cubic and GoodOrder are those in the linked definitions.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/CubicDirection.lean#L22-L143

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered

set_option autoImplicit false

namespace FourCubes
namespace Recovery





/-- The cleared-denominator recovery of the primitive cubic direction, and
the exact proportionality identity of Section 3. -/
theorem exists_cubic_direction_minimum (x : Quadruple ℤ) (hsum : x.cubeSum = 0)
    (ho : GoodOrder x) :
    ∃ v : Triple ℤ, 0 < height v ∧ ¬ (3 : ℤ) ∣ height v ∧
      igcd3 v.a v.b v.c = 1 ∧
      (cubic v).scale (-x.y-x.w) = x.scale (height v * p v) := by sorry

end Recovery
end FourCubes
