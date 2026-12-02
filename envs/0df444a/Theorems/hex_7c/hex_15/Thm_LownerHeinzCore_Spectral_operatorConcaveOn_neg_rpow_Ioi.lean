-- Prove2me | Theorems.hex_7c.hex_15.Thm_LownerHeinzCore_Spectral_operatorConcaveOn_neg_rpow_Ioi
-- name    : LownerHeinzCore.Spectral.operatorConcaveOn_neg_rpow_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:16.848169+00:00
-- url     : https://prove2.me/theorems/7c157418-6d45-5c74-a07a-8d0e0d07ff22
-- title:
--   Spectral: operator Concave On neg rpow Ioi
-- statement:
--   Spectral-order version of
--   `LownerHeinzCore.operatorConcaveOn_neg_rpow_Ioi`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L158-L161
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L158-L161

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_fd.hex_4b.Thm_LownerHeinzCore_operatorConcaveOn_neg_rpow_Ioi

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33

theorem LownerHeinzCore.Spectral.operatorConcaveOn_neg_rpow_Ioi : ∀ p ∈ Set.Icc (-1 : ℝ) 0,
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x ↦ -(x ^ p)) := by sorry
