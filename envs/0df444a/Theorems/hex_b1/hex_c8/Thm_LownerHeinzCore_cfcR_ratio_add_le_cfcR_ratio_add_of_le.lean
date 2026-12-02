-- Prove2me | Theorems.hex_b1.hex_c8.Thm_LownerHeinzCore_cfcR_ratio_add_le_cfcR_ratio_add_of_le
-- name    : LownerHeinzCore.cfcR_ratio_add_le_cfcR_ratio_add_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:48.340156+00:00
-- url     : https://prove2.me/theorems/b1c85657-79bc-590f-ae8a-cd1c830955e9
-- title:
--   Lowner Heinz Core: cfc R ratio add le cfc R ratio add of le
-- statement:
--   The ratio functional calculus `x / (x + t)` is monotone on the positive cone.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L94-L99
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L94-L99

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
omit [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.cfcR_ratio_add_le_cfcR_ratio_add_of_le {t : ℝ} (ht : 0 < t)
    {A B : 𝓐} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ici (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ici (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ x / (x + t)) B ≤ cfcR (fun x : ℝ ↦ x / (x + t)) A := by sorry
