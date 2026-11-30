-- Prove2me | Theorems.hex_a2.hex_76.Thm_QEC_Distillation_hActualRawTree_retainsComplementLeaf
-- name    : QEC.Distillation.hActualRawTree_retainsComplementLeaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T21:33:24.798175+00:00
-- url     : https://prove2.me/theorems/a2760940-1f26-4e88-8b5b-b21531371b16
-- title:
--   Distillation: h Actual Raw Tree retains Complement Leaf
-- statement:
--   Away from the immediate target and with a nonzero phase budget, the raw H
--   tree is literally the appended positive and complementary negative branches.
--   This is a conditional structural statement because `target = 0` or a zero
--   budget legitimately stops before either branch is attempted.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L1294-L1306
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L1294-L1306

import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
open AdaptiveIdealClifford PhaseInjection

theorem QEC.Distillation.hActualRawTree_retainsComplementLeaf
    (h : DensityOperator QubitSpace) (target : ZMod 8) (blocks : Nat)
    (rho : DensityOperator QubitSpace)
    (htarget : (0 : ZMod 8) ≠ target) (hblocks : 0 < blocks) :
    hActualRawTree h target blocks rho =
      hRetry h target (8 * blocks - 1) 1 ({.h} : ResourceLedger BK05ResourceToken)
        [true] (hStepRaw h true rho.toOperator)
      ++
      hRetry h target (8 * blocks - 1) (-1) ({.h} : ResourceLedger BK05ResourceToken)
        [false] (hStepRaw h false rho.toOperator) := by sorry
