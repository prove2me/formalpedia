-- Prove2me | Theorems.hex_84.hex_fe.Thm_LownerHeinzCore_nonneg_of_spectrum_subset_Ici
-- name    : LownerHeinzCore.nonneg_of_spectrum_subset_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:25.823477+00:00
-- url     : https://prove2.me/theorems/84feb65b-cd4d-5708-b06f-ba6a23eb8a40
-- title:
--   Lowner Heinz Core: nonneg of spectrum subset Ici
-- statement:
--   A self-adjoint element with spectrum in `[0, ∞)` is nonnegative.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L32-L37
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L32-L37

import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)] [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.nonneg_of_spectrum_subset_Ici {X : 𝓐} (hX : IsSelfAdjoint X)
    (Xs : spectrum ℝ X ⊆ Set.Ici (0 : ℝ)) : 0 ≤ X := by sorry
