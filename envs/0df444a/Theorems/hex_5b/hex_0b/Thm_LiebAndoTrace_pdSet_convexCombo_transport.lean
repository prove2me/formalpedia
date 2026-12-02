-- Prove2me | Theorems.hex_5b.hex_0b.Thm_LiebAndoTrace_pdSet_convexCombo_transport
-- name    : LiebAndoTrace.pdSet_convexCombo_transport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:53.01317+00:00
-- url     : https://prove2.me/theorems/5b0b7349-b519-5c89-b478-27371e6ee7af
-- title:
--   Lieb Ando Trace: pd Set convex Combo transport
-- statement:
--   Convex combinations preserve `pdSet` (strict positivity).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/PositiveDefiniteGeometry.lean#L39-L61
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/PositiveDefiniteGeometry.lean#L39-L61

import Definitions.hex_b2.hex_1b.Def_Quantum_TraceInequality_LiebAndo_HSBridgeCore
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
set_option autoImplicit true
open LiebAndoTrace
universe u
open LownerHeinzTheorem
open GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace
open OperatorGeometricMean
open Module.End Polynomial
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ] [Nontrivial ℋ]
attribute [local instance] LiebAndoTrace.geometryNonnegSpectrumClass
omit [FiniteDimensional ℂ ℋ]

theorem LiebAndoTrace.pdSet_convexCombo_transport {A B : (ℋ →L[ℂ] ℋ)} {t : ℝ}
    (hA : A ∈ pdSet (ℋ := ℋ)) (hB : B ∈ pdSet (ℋ := ℋ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • A + t • B) ∈ pdSet (ℋ := ℋ) := by sorry
