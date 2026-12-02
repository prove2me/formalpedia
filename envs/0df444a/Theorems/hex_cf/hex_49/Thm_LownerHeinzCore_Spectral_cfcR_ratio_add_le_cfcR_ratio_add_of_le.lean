-- Prove2me | Theorems.hex_cf.hex_49.Thm_LownerHeinzCore_Spectral_cfcR_ratio_add_le_cfcR_ratio_add_of_le
-- name    : LownerHeinzCore.Spectral.cfcR_ratio_add_le_cfcR_ratio_add_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:59.513372+00:00
-- url     : https://prove2.me/theorems/cf49c916-94a7-5942-9e07-5c227f3fe947
-- title:
--   Spectral: cfc R ratio add le cfc R ratio add of le
-- statement:
--   Spectral-order monotonicity of the ratio functional calculus.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L94-L99
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L94-L99

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_b1.hex_c8.Thm_LownerHeinzCore_cfcR_ratio_add_le_cfcR_ratio_add_of_le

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

theorem LownerHeinzCore.Spectral.cfcR_ratio_add_le_cfcR_ratio_add_of_le {t : ℝ} (ht : 0 < t)
    {A B : 𝓐} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ici (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ici (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ x / (x + t)) B ≤ cfcR (fun x : ℝ ↦ x / (x + t)) A := by sorry
