-- Prove2me | Theorems.hex_66.hex_5c.Thm_LownerHeinzCore_cfcR_rpow_le_cfcR_rpow_of_le
-- name    : LownerHeinzCore.cfcR_rpow_le_cfcR_rpow_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:03.888235+00:00
-- url     : https://prove2.me/theorems/665cfb00-b5cd-57b9-ba8d-d4437801d725
-- title:
--   Lowner Heinz Core: cfc R rpow le cfc R rpow of le
-- statement:
--   The real-power functional calculus is monotone for exponents in `[0, 1]`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L223-L228
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L223-L228

import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐]

theorem LownerHeinzCore.cfcR_rpow_le_cfcR_rpow_of_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {A B : 𝓐} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ici (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ici (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ x ^ p) B ≤ cfcR (fun x : ℝ ↦ x ^ p) A := by sorry
