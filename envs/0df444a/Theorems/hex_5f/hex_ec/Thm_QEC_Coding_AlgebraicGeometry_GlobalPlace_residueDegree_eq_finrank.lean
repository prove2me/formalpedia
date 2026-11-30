-- Prove2me | Theorems.hex_5f.hex_ec.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_residueDegree_eq_finrank
-- name    : QEC.Coding.AlgebraicGeometry.GlobalPlace.residueDegree_eq_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T18:17:50.532608+00:00
-- url     : https://prove2.me/theorems/5fecf3e9-c843-4440-91d4-3135422ce264
-- title:
--   Global Place: residue Degree eq finrank
-- statement:
--   The all-place residue degree transported from the complete two-chart
--   construction is the dimension of the place's actual residue field over the
--   constant field.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Places/TwoChartGlobalPlace.lean#L1835-L1885
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Places/TwoChartGlobalPlace.lean#L1835-L1885

import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Algebra.Order.Hom.MonoidWithZero
import Mathlib.Algebra.Order.Hom.TypeTags
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Finsupp.Basic
import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Definitions.hex_6e.hex_2f.Def_QEC_Coding_AlgebraicGeometry_Places_AffinePlaceDegree
import Definitions.hex_45.hex_e8.Def_QEC_Coding_AlgebraicGeometry_Divisors_AffinePrincipalDivisor
import Definitions.hex_a7.hex_28.Def_QEC_Coding_AlgebraicGeometry_Places_GlobalPlace
import Definitions.hex_69.hex_37.Def_QEC_Coding_AlgebraicGeometry_Places_InverseInfinityFibre
import Definitions.hex_ac.hex_67.Def_QEC_Coding_AlgebraicGeometry_Places_RationalPlace
import Definitions.hex_2d.hex_b1.Def_QEC_Coding_AlgebraicGeometry_Places_TwoChartGlobalPlace
set_option autoImplicit false
open scoped Polynomial RatFunc WithZero
open MonoidWithZeroHom
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry

theorem QEC.Coding.AlgebraicGeometry.GlobalPlace.residueDegree_eq_finrank
    {k F : Type*} [Field k] [Finite k] [Field F]
    [π : Algebra k[X] F] [ρ : Algebra k⟮X⟯ F]
    [τ : IsScalarTower k[X] k⟮X⟯ F]
    [φ : _root_.FunctionField k F]
    [σ : Algebra.IsSeparable k⟮X⟯ F] [κ : Algebra k F]
    (P : @GlobalPlace k F _ _ _ κ) :
    letI : Algebra k (GlobalPlace.residueField P) := GlobalPlace.residueAlgebra P
    letI : FiniteDimensional k (GlobalPlace.residueField P) :=
      GlobalPlace.residueField_finiteDimensional P
    GlobalPlace.residueDegree P = Module.finrank k (GlobalPlace.residueField P) := by sorry
