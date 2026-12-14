-- Prove2me | Theorems.hex_55.hex_dd.Thm_FourCubes_Eisenstein_integerRing_lambda_prime
-- name    : FourCubes.Eisenstein.integerRing_lambda_prime
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:16:43.954691+00:00
-- url     : https://prove2.me/theorems/55dd975a-675e-5db6-b745-ba23c86d31f2
-- title:
--   Primality of one minus the Eisenstein root
-- statement:
--   In the integral quadratic algebra defining the Eisenstein integers, the element 1−ω is prime.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/EisensteinNorm.lean#L197-L223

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
















































theorem integerRing_lambda_prime : Prime (1 - (QuadraticAlgebra.omega : IntegerRing)) := by sorry
























end Eisenstein
end FourCubes
