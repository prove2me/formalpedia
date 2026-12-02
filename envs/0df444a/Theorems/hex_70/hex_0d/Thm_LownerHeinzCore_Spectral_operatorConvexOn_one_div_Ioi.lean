-- Prove2me | Theorems.hex_70.hex_0d.Thm_LownerHeinzCore_Spectral_operatorConvexOn_one_div_Ioi
-- name    : LownerHeinzCore.Spectral.operatorConvexOn_one_div_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:39.703469+00:00
-- url     : https://prove2.me/theorems/700d50be-68be-5e0d-8c98-8d28cfcd109a
-- title:
--   Spectral: operator Convex On one div Ioi
-- statement:
--   Spectral-order version of `LownerHeinzCore.operatorConvexOn_one_div_Ioi`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L54-L56
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L54-L56

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_d6.hex_c7.Thm_LownerHeinzCore_operatorConvexOn_one_div_Ioi

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33

theorem LownerHeinzCore.Spectral.operatorConvexOn_one_div_Ioi :
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ 1 / x) := by sorry
