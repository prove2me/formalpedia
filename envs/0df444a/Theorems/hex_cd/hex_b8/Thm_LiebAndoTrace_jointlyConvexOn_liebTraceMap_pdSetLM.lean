-- Prove2me | Theorems.hex_cd.hex_b8.Thm_LiebAndoTrace_jointlyConvexOn_liebTraceMap_pdSetLM
-- name    : LiebAndoTrace.jointlyConvexOn_liebTraceMap_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:45:12.164459+00:00
-- url     : https://prove2.me/theorems/cdb8ec44-21a9-54ca-81b7-450dac0f3e52
-- title:
--   Lieb Ando Trace: jointly Convex On lieb Trace Map pd Set LM
-- statement:
--   Joint convexity on the positive-definite cone for `1 ≤ s ≤ 2` of the real part
--   of the trace `Tr (A ^ s * star K * B ^ (1 - s) * K)`, for fixed `K : L ℋ`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsCore.lean#L88-L142
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsCore.lean#L88-L142

import Definitions.hex_c4.hex_75.Def_Quantum_TraceInequality_LiebAndo_LinearMapsDirect
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
set_option autoImplicit true
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean SandwichedRenyiRelativeEntropy
open LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
variable [Nontrivial ℋ]

theorem LiebAndoTrace.jointlyConvexOn_liebTraceMap_pdSetLM
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (K : L ℋ) :
    JointlyConvexOn pdSetLM pdSetLM (liebTraceMap s K) := by sorry
