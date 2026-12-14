-- Prove2me | Theorems.hex_c4.hex_9a.Thm_FourCubes_Recovery_exists_lift_minimum
-- name    : FourCubes.Recovery.exists_lift_minimum
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:38:58.936888+00:00
-- url     : https://prove2.me/theorems/c49af145-22d2-5d8a-8a7e-dfe8ec5480a8
-- title:
--   Exact integral lift with prescribed scale
-- statement:
--   For a primitive integral triple v=(a,b,c) of positive height a−b not divisible by 3 and any integer k, there is an eleven-parameter tuple P with recoveryVector(P)=v, D(P)=content(cubic(v)), and scale P.k=k.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/IntegerLift.lean#L104-L154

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
import Theorems.hex_22.hex_5a.Thm_FourCubes_Eisenstein_exists_norm_direction_minimum
import Theorems.hex_0b.hex_91.Thm_FourCubes_Recovery_cubic_content_minimum

set_option autoImplicit false

namespace FourCubes
namespace Recovery



















/-- Recover the three norm pairs and assemble the same lift R used in G. -/
theorem exists_lift_minimum (v : Triple ℤ) (hprim : igcd3 v.a v.b v.c = 1)
    (hh : 0 < height v) (h3 : ¬ (3 : ℤ) ∣ height v) (k : ℤ) :
    ∃ P : Parameters ℤ, recoveryVector P=v ∧
      P.D=(cubic v).content ∧ P.k=k := by sorry

end Recovery
end FourCubes
