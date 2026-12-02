-- Prove2me | Theorems.hex_54.hex_e1.Thm_LownerHeinzCore_Spectral_operatorConcaveOn_ratio_add_t_Ici
-- name    : LownerHeinzCore.Spectral.operatorConcaveOn_ratio_add_t_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:45.933608+00:00
-- url     : https://prove2.me/theorems/54e14a0e-f491-55af-9e4d-13f87b35e956
-- title:
--   Spectral: operator Concave On ratio add t Ici
-- statement:
--   Spectral-order version of `LownerHeinzCore.operatorConcaveOn_ratio_add_t_Ici`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L102-L106
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L102-L106

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_ce.hex_07.Thm_LownerHeinzCore_operatorConcaveOn_ratio_add_t_Ici

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33

theorem LownerHeinzCore.Spectral.operatorConcaveOn_ratio_add_t_Ici :
  ∀ t : ℝ, 0 < t →
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x / (x + t)) := by sorry
