-- Prove2me | Theorems.hex_a1.hex_16.Thm_LownerHeinzCore_Spectral_ratio_add_t_operatorMonotoneOn_Ici
-- name    : LownerHeinzCore.Spectral.ratio_add_t_operatorMonotoneOn_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:35.887144+00:00
-- url     : https://prove2.me/theorems/a1161185-edad-5160-916d-cbd023bba619
-- title:
--   Spectral: ratio add t operator Monotone On Ici
-- statement:
--   Spectral-order version of `LownerHeinzCore.ratio_add_t_operatorMonotoneOn_Ici`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L85-L89
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L85-L89

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_7a.hex_11.Thm_LownerHeinzCore_ratio_add_t_operatorMonotoneOn_Ici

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

theorem LownerHeinzCore.Spectral.ratio_add_t_operatorMonotoneOn_Ici :
  ∀ t : ℝ, 0 < t →
    OperatorMonotoneOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x / (x + t)) := by sorry
