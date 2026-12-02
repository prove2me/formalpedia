-- Prove2me | Theorems.hex_a7.hex_f5.Thm_LownerHeinzCore_cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
-- name    : LownerHeinzCore.cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:29.475734+00:00
-- url     : https://prove2.me/theorems/a7f5a0cf-f068-5578-ae88-2ff87c469071
-- title:
--   Lowner Heinz Core: cfc R neg rpow le cfc R neg rpow of le
-- statement:
--   The negative real-power functional calculus is monotone after negation.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/NegPow.lean#L136-L142
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/NegPow.lean#L136-L142

import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐]

theorem LownerHeinzCore.cfcR_neg_rpow_le_cfcR_neg_rpow_of_le {p : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 0) {A B : 𝓐}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ioi (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ioi (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ -(x ^ p)) B ≤ cfcR (fun x : ℝ ↦ -(x ^ p)) A := by sorry
