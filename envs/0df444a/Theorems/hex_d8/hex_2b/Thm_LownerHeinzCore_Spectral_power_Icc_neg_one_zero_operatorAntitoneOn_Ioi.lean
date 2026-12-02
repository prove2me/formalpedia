-- Prove2me | Theorems.hex_d8.hex_2b.Thm_LownerHeinzCore_Spectral_power_Icc_neg_one_zero_operatorAntitoneOn_Ioi
-- name    : LownerHeinzCore.Spectral.power_Icc_neg_one_zero_operatorAntitoneOn_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:52.556149+00:00
-- url     : https://prove2.me/theorems/d82bc84e-aeeb-556f-a162-0c4977010b5a
-- title:
--   Spectral: power Icc neg one zero operator Antitone On Ioi
-- statement:
--   Spectral-order version of `LownerHeinzCore.power_Icc_neg_one_zero_operatorAntitoneOn_Ioi`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L165-L168
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L165-L168

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_c8.hex_80.Thm_LownerHeinzCore_power_Icc_neg_one_zero_operatorAntitoneOn_Ioi

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33
omit [Nontrivial 𝓐]

theorem LownerHeinzCore.Spectral.power_Icc_neg_one_zero_operatorAntitoneOn_Ioi (p : ℝ)
    (hp : p ∈ Set.Icc (-1 : ℝ) 0) :
    OperatorAntitoneOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ p) := by sorry
