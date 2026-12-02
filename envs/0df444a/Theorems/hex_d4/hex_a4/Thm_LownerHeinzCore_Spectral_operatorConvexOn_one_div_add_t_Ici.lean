-- Prove2me | Theorems.hex_d4.hex_a4.Thm_LownerHeinzCore_Spectral_operatorConvexOn_one_div_add_t_Ici
-- name    : LownerHeinzCore.Spectral.operatorConvexOn_one_div_add_t_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:10.824998+00:00
-- url     : https://prove2.me/theorems/d4a41224-1de7-5821-9e64-3a9fdc1d1509
-- title:
--   Spectral: operator Convex On one div add t Ici
-- statement:
--   Spectral-order version of `LownerHeinzCore.operatorConvexOn_one_div_add_t_Ici`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L77-L81
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L77-L81

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_cd.hex_d0.Thm_LownerHeinzCore_operatorConvexOn_one_div_add_t_Ici

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33

theorem LownerHeinzCore.Spectral.operatorConvexOn_one_div_add_t_Ici :
  ∀ t : ℝ, 0 < t →
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ 1 / (x + t)) := by sorry
