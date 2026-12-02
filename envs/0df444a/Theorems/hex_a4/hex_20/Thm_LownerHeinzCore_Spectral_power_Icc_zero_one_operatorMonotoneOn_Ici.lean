-- Prove2me | Theorems.hex_a4.hex_20.Thm_LownerHeinzCore_Spectral_power_Icc_zero_one_operatorMonotoneOn_Ici
-- name    : LownerHeinzCore.Spectral.power_Icc_zero_one_operatorMonotoneOn_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:31.783284+00:00
-- url     : https://prove2.me/theorems/a420dda0-d626-5e6a-8a1a-0cab9fb0afef
-- title:
--   Spectral: power Icc zero one operator Monotone On Ici
-- statement:
--   Spectral-order version of `LownerHeinzCore.power_Icc_zero_one_operatorMonotoneOn_Ici`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L110-L113
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L110-L113

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_07.hex_96.Thm_LownerHeinzCore_power_Icc_zero_one_operatorMonotoneOn_Ici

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

theorem LownerHeinzCore.Spectral.power_Icc_zero_one_operatorMonotoneOn_Ici : ∀ p ∈ Set.Icc (0 : ℝ) 1,
    OperatorMonotoneOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x ↦ x ^ p) := by sorry
