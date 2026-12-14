-- Prove2me | Theorems.hex_a3.hex_46.Thm_FourCubes_Quadruple_content_pos
-- name    : FourCubes.Quadruple.content_pos
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T21:49:02.636812+00:00
-- url     : https://prove2.me/theorems/a3461ccc-1d17-513c-86b5-2d2438e694d7
-- title:
--   Positive content of a nonzero integer quadruple
-- statement:
--   The nonnegative gcd of the four coordinates of a nonzero integer quadruple is positive.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/CommonFactor.lean#L89-L103

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor

set_option autoImplicit false

/-!
# The exact content of the auxiliary cubic

Here "content" means the positive gcd of the coordinates at an integer point.
The identities and gcd computations are in the ordinary integers.
-/

namespace FourCubes
































namespace Quadruple







theorem content_pos {q : Quadruple ℤ} (h : q ≠ ⟨0, 0, 0, 0⟩) : 0 < q.content := by sorry



end Quadruple

namespace Recovery







































end Recovery
end FourCubes
