-- Prove2me | Theorems.hex_73.hex_ab.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_orderIndexSpecialLift_to_global_mem_order
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.orderIndexSpecialLift_to_global_mem_order
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T16:10:53.184039+00:00
-- url     : https://prove2.me/theorems/73ab3244-6a65-4b63-93ac-bafe801636da
-- title:
--   Cartwright Steger: order Index Special Lift to global mem order
-- statement:
--   The Cartwright Steger construction uses the order Index Special Lift to global mem order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/StrongApproximation.lean#L1794-L1803
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/StrongApproximation.lean#L1794-L1803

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

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.orderIndexSpecialLift_to_global_mem_order
    (P : BasePrime) (r : Rank) (level : Nat)
    (s : Matrix.SpecialLinearGroup (Fin r.matrixRank)
      (ResidueField P r level)) :
    (orderIndexMatrixLift P r level
        (s : Matrix (Fin r.matrixRank) (Fin r.matrixRank)
          (ResidueField P r level))).map
        (constantArithmeticToSplittingFunctionField P r) ∈
      CartwrightStegerOrder P r := by sorry
