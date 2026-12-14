-- Prove2me | Theorems.hex_9f.hex_28.Thm_FourCubes_Minimum_inert_eisenstein_norm_residue_zero
-- name    : FourCubes.Minimum.inert_eisenstein_norm_residue_zero
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:33:17.169346+00:00
-- url     : https://prove2.me/theorems/9f28e68e-dd92-5e0b-ad93-e600d5046766
-- title:
--   Anisotropy of the Eisenstein norm at an inert prime
-- statement:
--   For a prime p≡2 mod 3 and a,b in ZMod p, if a²−ab+b²=0 then a=b=0.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumInertNorm.lean#L17-L34

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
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
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic

set_option autoImplicit false

namespace FourCubes.Minimum



/-- The Eisenstein norm is anisotropic over the residue field of a
prime congruent to 2 modulo 3. -/
theorem inert_eisenstein_norm_residue_zero (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2)
    (a b : ZMod p) (h : a^2-a*b+b^2 = 0) : a = 0 ∧ b = 0 := by sorry













end FourCubes.Minimum
