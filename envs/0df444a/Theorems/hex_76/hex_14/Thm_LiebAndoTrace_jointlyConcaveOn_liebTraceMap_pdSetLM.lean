-- Prove2me | Theorems.hex_76.hex_14.Thm_LiebAndoTrace_jointlyConcaveOn_liebTraceMap_pdSetLM
-- name    : LiebAndoTrace.jointlyConcaveOn_liebTraceMap_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:55:12.812311+00:00
-- url     : https://prove2.me/theorems/76148332-1ce3-571f-b0af-0303b294c4c6
-- title:
--   Lieb Ando Trace: jointly Concave On lieb Trace Map pd Set LM
-- statement:
--   Joint concavity on the positive-definite cone for `0 < s < 1` of the real part
--   of the trace `Tr (A ^ s * star K * B ^ (1 - s) * K)`, for fixed `K : L ℋ`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsCore.lean#L30-L84
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsCore.lean#L30-L84

import Definitions.hex_c4.hex_75.Def_Quantum_TraceInequality_LiebAndo_LinearMapsDirect
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
set_option autoImplicit true
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean SandwichedRenyiRelativeEntropy
open LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
variable [Nontrivial ℋ]

theorem LiebAndoTrace.jointlyConcaveOn_liebTraceMap_pdSetLM
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (K : L ℋ) :
    JointlyConcaveOn pdSetLM pdSetLM (liebTraceMap s K) := by sorry
