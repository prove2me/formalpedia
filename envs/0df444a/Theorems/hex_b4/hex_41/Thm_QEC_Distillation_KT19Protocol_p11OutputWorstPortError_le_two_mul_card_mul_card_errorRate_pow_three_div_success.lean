-- Prove2me | Theorems.hex_b4.hex_41.Thm_QEC_Distillation_KT19Protocol_p11OutputWorstPortError_le_two_mul_card_mul_card_errorRate_pow_three_div_success
-- name    : QEC.Distillation.KT19Protocol.p11OutputWorstPortError_le_two_mul_card_mul_card_errorRate_pow_three_div_success
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-09T14:34:08.4385+00:00
-- url     : https://prove2.me/theorems/b4419822-8566-4b82-8f76-85e41c7522a5
-- title:
--   KT19 Protocol: p11 Output Worst Port Error le two mul card mul card error Rate pow three div success
-- statement:
--   Distance three therefore gives a success-adjusted cubic bound for the
--   actual p=11 worst-port magic-register readout error.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/PrimeQuditProtocol/Protocol.lean#L4536-L4560
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/PrimeQuditProtocol/Protocol.lean#L4536-L4560

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_c3.hex_aa.Def_QEC_Distillation_PrimeQuditProtocol_MagicResource
import Definitions.hex_38.hex_2c.Def_QEC_Distillation_PrimeQuditProtocol_P11CubicBridge
import Definitions.hex_5a.hex_13.Def_QEC_Distillation_Core_MagicStateProtocol
import Definitions.hex_1b.hex_7b.Def_QEC_Distillation_Core_Overhead
import Definitions.hex_3d.hex_01.Def_QEC_Distillation_Core_FiniteInstrumentBinaryRun
import Definitions.hex_e3.hex_39.Def_QEC_Distillation_Core_FiniteDecodedTrace
import Definitions.hex_1a.hex_62.Def_QEC_Semantics_Instruments_Branches_BranchOperatorLinear
import Definitions.hex_39.hex_64.Def_QEC_Semantics_Instruments_Sequential_Composition
import Definitions.hex_45.hex_fb.Def_QEC_Distillation_PrimeQuditProtocol_Protocol
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.KT19Protocol
open Semantics
open QEC.Coding
open QEC.Coding.KT19ReedSolomon
open QEC.Distillation.KT19PrimeQuditCSS
open QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS
open QEC.Distillation.KT19P11ReedSolomonCubicBridge
attribute [local instance]
  QEC.Distillation.KT19PrimeQuditCSS.primeQuditRegisterLabelFintype
attribute [local instance] QEC.Distillation.KT19Protocol.instKT19ProtocolClassicalDecidable
attribute [local instance] QEC.Distillation.KT19Protocol.instKT19ProtocolClassicalDecidable
universe u
variable (p : Nat) [NeZero p]
variable {Site : Type u} [Fintype Site] [DecidableEq Site]
variable {q : Nat} [NeZero q] [Fact q.Prime]
variable {Logical Stabilizer : Type u} [Fintype Logical] [Fintype Stabilizer]
attribute [local instance] QEC.Distillation.KT19Protocol.p11Prime
attribute [local instance] QEC.Distillation.KT19Protocol.p11NeZero
attribute [local instance] QEC.Distillation.KT19Protocol.p11Prime QEC.Distillation.KT19Protocol.p11NeZero

theorem QEC.Distillation.KT19Protocol.p11OutputWorstPortError_le_two_mul_card_mul_card_errorRate_pow_three_div_success
    (mu : ZMod 11 → ℝ) (hmu_nonneg : ∀ a : ZMod 11, 0 ≤ mu a)
    (hmu_sum : ∑ a : ZMod 11, mu a = 1)
    (heps : kt19ErrorRate mu < 1) :
    kt19OutputWorstPortError
      ((kt19Run p11CubicRowFamily mu hmu_nonneg hmu_sum).acceptedOutput) ≤
      2 * (Fintype.card (PrimeQuditRegisterLabel 11 (Fin 2)) : ℝ) *
        (((Fintype.card (Word (ZMod 11) (KeptPunctureLocation 11 2)) : ℝ) *
          kt19ErrorRate mu ^ 3) /
          kt19Success p11CubicRowFamily mu hmu_nonneg hmu_sum) := by sorry
