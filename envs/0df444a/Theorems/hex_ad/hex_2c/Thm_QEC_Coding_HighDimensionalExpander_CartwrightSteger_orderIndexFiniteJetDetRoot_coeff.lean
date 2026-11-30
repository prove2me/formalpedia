-- Prove2me | Theorems.hex_ad.hex_2c.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_orderIndexFiniteJetDetRoot_coeff
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.orderIndexFiniteJetDetRoot_coeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T15:47:12.398748+00:00
-- url     : https://prove2.me/theorems/ad2c42aa-39b2-4d60-8f47-955350a8dd64
-- title:
--   Cartwright Steger: order Index Finite Jet Det Root coeff
-- statement:
--   The determinant-correcting Hensel root itself is invisible in every
--   coefficient below the requested precision.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/StrongApproximation.lean#L2840-L2860
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/StrongApproximation.lean#L2840-L2860

import Definitions.hex_6b.hex_13.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_SimpleTransitivity
import Definitions.hex_74.hex_55.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Projective_SpecialLinear
import Definitions.hex_0e.hex_1d.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Order_Reduction
import Definitions.hex_bc.hex_b4.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicDivisionAlgebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Definitions.hex_22.hex_00.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_StrongApproximation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups SphericalHecke.LocalTopology Valued

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.orderIndexFiniteJetDetRoot_coeff
    (P : BasePrime) (r : Rank) (level : Nat)
    (s : Matrix.SpecialLinearGroup (Fin r.matrixRank)
      (PowerSeries (ResidueField P r level)))
    (n : Nat) (hn : 0 < n) (k : Nat) (hk : k < n) :
    PowerSeries.coeff k
        (orderIndexFiniteJetDetRoot P r level s n hn) =
      PowerSeries.coeff k 1 := by sorry
