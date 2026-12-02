-- Prove2me | Theorems.hex_4f.hex_80.Thm_LownerHeinzCore_Spectral_cfcR_rpow_le_cfcR_rpow_of_le
-- name    : LownerHeinzCore.Spectral.cfcR_rpow_le_cfcR_rpow_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:12.920873+00:00
-- url     : https://prove2.me/theorems/4f80aba2-3496-57f3-a231-2fc38043857f
-- title:
--   Spectral: cfc R rpow le cfc R rpow of le
-- statement:
--   Spectral-order monotonicity of real powers for exponents in `[0, 1]`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L118-L123
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L118-L123

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_66.hex_5c.Thm_LownerHeinzCore_cfcR_rpow_le_cfcR_rpow_of_le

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

theorem LownerHeinzCore.Spectral.cfcR_rpow_le_cfcR_rpow_of_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {A B : 𝓐} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ici (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ici (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ x ^ p) B ≤ cfcR (fun x : ℝ ↦ x ^ p) A := by sorry
