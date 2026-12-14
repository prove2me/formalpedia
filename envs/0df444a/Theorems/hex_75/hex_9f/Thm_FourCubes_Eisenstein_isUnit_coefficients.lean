-- Prove2me | Theorems.hex_75.hex_9f.Thm_FourCubes_Eisenstein_isUnit_coefficients
-- name    : FourCubes.Eisenstein.isUnit_coefficients
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:17:07.125475+00:00
-- url     : https://prove2.me/theorems/759fef8f-e054-5625-9527-d049a7eda137
-- title:
--   Six possible coefficient pairs of an Eisenstein unit
-- statement:
--   If x is a unit in the integral Eisenstein coefficient-pair ring with ω²+ω+1=0, its coefficients lie in the list (1,0),(−1,0),(0,1),(0,−1),(1,1),(−1,−1).
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/EisensteinNorm.lean#L34-L63

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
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
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm

set_option autoImplicit false

/-!
# The Eisenstein norm and congruence direction

The kernel of evaluation at a root of X² + X + 1 modulo d has an element
of least positive norm. Euclidean division shows that this element
generates the kernel. The determinant of two particular multiples gives
the exact norm d without a separate finite-index computation.
-/

namespace FourCubes
namespace Eisenstein










/-- Every unit in the integral Eisenstein basis has one of these six
coefficient pairs. The multiplicative positive norm bounds both entries. -/
theorem isUnit_coefficients {x : Eisenstein ℤ} (hx : IsUnit x) :
    (x.re, x.im) ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)] :
      List (ℤ × ℤ)) := by sorry






























































end Eisenstein
end FourCubes
