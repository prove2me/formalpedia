-- Prove2me | Theorems.hex_59.hex_1c.Thm_FourCubes_Minimum_minimum_primitive_input_avoids_components_of_root_avoidance
-- name    : FourCubes.Minimum.minimum_primitive_input_avoids_components_of_root_avoidance
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:11:06.193551+00:00
-- url     : https://prove2.me/theorems/591c6bcd-f9dc-5ccb-8301-8acf26f1aebf
-- title:
--   minimum primitive input avoids components of root avoidance
-- statement:
--   Assume primitive root avoidance. Given a finite family of prime source components whose table maps satisfy the table ideal and whose arities are at most nine or at most ten with a nonzero source equation, and given a nonzero modulus and nonzero ordinary polynomial D, there exists an integral test input in the prescribed base congruence class, with primitive values and D nonzero, hitting none of the components.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumBranchCounting.lean#L79-L202

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity
import Definitions.hex_04.hex_04.Def_FourCubesMinimum_FourCubes_MinimumCoprimeSieve
import Definitions.hex_d6.hex_28.Def_FourCubesMinimum_FourCubes_MinimumHilbertNormalization
import Definitions.hex_b1.hex_40.Def_FourCubesMinimum_FourCubes_MinimumCoprimeCertificate
import Definitions.hex_86.hex_48.Def_FourCubesMinimum_FourCubes_MinimumRootAvoidance
import Theorems.hex_3a.hex_75.Thm_FourCubes_Minimum_fractionRing_finite_of_trdeg_le
import Theorems.hex_13.hex_30.Thm_FourCubes_Minimum_minimum_branch_component_trdeg_le
import Theorems.hex_c9.hex_00.Thm_FourCubes_Minimum_minimum_degree_one_branch_pole
import Theorems.hex_b8.hex_34.Thm_FourCubes_Minimum_minimum_high_degree_branch_test_obstruction
import Theorems.hex_eb.hex_1f.Thm_FourCubes_Minimum_minimum_nondominant_branch_obstruction
import Theorems.hex_7d.hex_ca.Thm_FourCubes_Minimum_minimum_ordinary_progression_no_common_factor
import Theorems.hex_48.hex_b9.Thm_FourCubes_Minimum_minimum_ordinary_test_no_fixed_prime
import Theorems.hex_65.hex_a4.Thm_FourCubes_Minimum_minimum_test_ordinary_no_rational_common_factor
import Theorems.hex_31.hex_b9.Thm_FourCubes_Minimum_pole_progression_of_nonpolynomial_branches

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial




/-- A finite family of small components can be simultaneously avoided at a
primitive test value, inside any prescribed base congruence class and
outside any prescribed proper polynomial zero set. -/
theorem minimum_primitive_input_avoids_components_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} (B : Finset ι) (n : ι → ℕ)
    (a : (b : ι) → Fin 11 × Bool → MvPolynomial (Fin (n b)) ℚ)
    (P : (b : ι) → Ideal (MvPolynomial (Fin (n b)) ℚ))
    (hprime : ∀ b ∈ B, (P b).IsPrime)
    (hbase : ∀ b ∈ B, minimumTableIdeal ≤ Ideal.comap (aeval (a b)).toRingHom (P b))
    (hsize : ∀ b ∈ B, n b ≤ 9 ∨ (n b ≤ 10 ∧ ∃ Q ∈ P b, Q ≠ 0))
    (N : ℕ) (hN : N ≠ 0) (D : MinimumOrdinaryPolynomial) (hD : D ≠ 0) :
    ∃ s : TestVariable → ℤ,
      (∀ i, s i ≡ minimumOrdinaryBaseInput i [ZMOD (N : ℤ)]) ∧
      minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval s) ∧
      D.eval (fun j => (s j : ℚ)) ≠ 0 ∧ ∀ b ∈ B, ¬ minimumComponentHit (a b) (P b) s := by sorry








end FourCubes.Minimum
