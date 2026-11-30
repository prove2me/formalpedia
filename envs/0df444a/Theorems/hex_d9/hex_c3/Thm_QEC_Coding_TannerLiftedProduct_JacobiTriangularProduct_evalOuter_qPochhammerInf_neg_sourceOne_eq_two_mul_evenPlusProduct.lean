-- Prove2me | Theorems.hex_d9.hex_c3.Thm_QEC_Coding_TannerLiftedProduct_JacobiTriangularProduct_evalOuter_qPochhammerInf_neg_sourceOne_eq_two_mul_evenPlusProduct
-- name    : QEC.Coding.TannerLiftedProduct.JacobiTriangularProduct.evalOuter_qPochhammerInf_neg_sourceOne_eq_two_mul_evenPlusProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T09:35:06.989697+00:00
-- url     : https://prove2.me/theorems/d9c3651a-4f3b-4aa7-b766-c6846163f53f
-- title:
--   Jacobi Triangular Product: eval Outer q Pochhammer Inf neg source One eq two mul even Plus Product
-- statement:
--   The Jacobi Triangular Product construction uses the eval Outer q Pochhammer Inf neg source One eq two mul even Plus Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiTriangularProduct.lean#L462-L478
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiTriangularProduct.lean#L462-L478

import Definitions.hex_87.hex_e3.Def_QEC_Coding_ExpanderCodes_JacobiCubeProduct
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Topology.WithTopology
import Definitions.hex_86.hex_ca.Def_QEC_Coding_ExpanderCodes_JacobiTriangularProduct
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology
open QEC.Coding.TannerLiftedProduct.JacobiTriangularProduct
open JacobiGeneralCore.FormalPowerSeries
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTriangularProduct.discreteRatUniformSpace
attribute [local instance] discreteRatUniformSpace
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTriangularProduct.discreteRatTopologicalSpace
attribute [local instance] discreteRatTopologicalSpace
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTriangularProduct.discreteRatUniformity
attribute [local instance] discreteRatUniformity
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTriangularProduct.discreteRatTopology
attribute [local instance] discreteRatTopology
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTriangularProduct.discreteTargetUniformSpace
attribute [local instance] discreteTargetUniformSpace
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTriangularProduct.discreteTargetTopologicalSpace
attribute [local instance] discreteTargetTopologicalSpace
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTriangularProduct.discreteTargetUniformity
attribute [local instance] discreteTargetUniformity
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTriangularProduct.discreteTargetTopology
attribute [local instance] discreteTargetTopology
set_option maxHeartbeats 800000

theorem QEC.Coding.TannerLiftedProduct.JacobiTriangularProduct.evalOuter_qPochhammerInf_neg_sourceOne_eq_two_mul_evenPlusProduct :
    evalOuter (qPochhammerInf (-sourceOne)) =
      2 * evaluatedEvenPlusProduct := by sorry
