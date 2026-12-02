-- Prove2me | Theorems.hex_80.hex_41.Thm_LownerHeinzCore_Spectral_cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
-- name    : LownerHeinzCore.Spectral.cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:51.378522+00:00
-- url     : https://prove2.me/theorems/804109cb-1ffb-5575-89a6-59c0f249a483
-- title:
--   Spectral: cfc R neg rpow le cfc R neg rpow of le
-- statement:
--   Spectral-order monotonicity of negative real powers after negation.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L148-L154
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L148-L154

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_a7.hex_f5.Thm_LownerHeinzCore_cfcR_neg_rpow_le_cfcR_neg_rpow_of_le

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

theorem LownerHeinzCore.Spectral.cfcR_neg_rpow_le_cfcR_neg_rpow_of_le {p : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 0) {A B : 𝓐}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ioi (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ioi (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ -(x ^ p)) B ≤ cfcR (fun x : ℝ ↦ -(x ^ p)) A := by sorry
