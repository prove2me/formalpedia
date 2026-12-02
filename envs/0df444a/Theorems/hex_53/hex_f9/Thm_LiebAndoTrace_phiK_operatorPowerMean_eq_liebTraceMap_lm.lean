-- Prove2me | Theorems.hex_53.hex_f9.Thm_LiebAndoTrace_phiK_operatorPowerMean_eq_liebTraceMap_lm
-- name    : LiebAndoTrace.phiK_operatorPowerMean_eq_liebTraceMap_lm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:42:11.632869+00:00
-- url     : https://prove2.me/theorems/53f904ad-169e-5532-813e-39e22c887ab3
-- title:
--   Lieb Ando Trace: phi K operator Power Mean eq lieb Trace Map lm
-- statement:
--   Direct HS vector-state identification, stated with the LM trace map.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsDirect.lean#L304-L461
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsDirect.lean#L304-L461

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_1b.hex_64.Def_Quantum_TraceInequality_LiebAndo_TraceMapLM
import Definitions.hex_c4.hex_75.Def_Quantum_TraceInequality_LiebAndo_LinearMapsDirect
set_option autoImplicit true
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean Module.End Polynomial
open LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
attribute [local instance] LiebAndoTrace.linearTraceNonnegSpectrumClass
variable [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem LiebAndoTrace.phiK_operatorPowerMean_eq_liebTraceMap_lm
    {s : ℝ} (K₀ A₀ B₀ : L ℋ)
    (hA : A₀ ∈ SandwichedRenyiRelativeEntropy.pdSetLM (ℋ := ℋ))
    (hB : B₀ ∈ SandwichedRenyiRelativeEntropy.pdSetLM (ℋ := ℋ)) :
    phiK K₀.toContinuousLinearMap
      (operatorPowerMean (ℋ := HSOp ℋ) s 1
        (leftMulHS A₀.toContinuousLinearMap) (rightMulHS B₀.toContinuousLinearMap)) =
      liebTraceMap s K₀ A₀ B₀ := by sorry
