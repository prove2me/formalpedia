-- Prove2me | Theorems.hex_9c.hex_5b.Thm_FourCubes_Recovery_d1_coprime_d2
-- name    : FourCubes.Recovery.d1_coprime_d2
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T21:49:52.98417+00:00
-- url     : https://prove2.me/theorems/9c5b7fa6-d95e-586b-bddd-4a401755c5bb
-- title:
--   Coprimality of the first two recovery factors
-- statement:
--   For a primitive integral triple v=(a,b,c), the integers d₁=gcd(c,a²+ab+b²) and d₂=gcd(a+b−c,a²+ab+b²) are coprime.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/CommonFactor.lean#L181-L197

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











end Quadruple

namespace Recovery



























theorem d1_coprime_d2 {v : Triple ℤ} (hprim : igcd3 v.a v.b v.c = 1) :
    IsCoprime (d1 v) (d2 v) := by sorry











end Recovery
end FourCubes
