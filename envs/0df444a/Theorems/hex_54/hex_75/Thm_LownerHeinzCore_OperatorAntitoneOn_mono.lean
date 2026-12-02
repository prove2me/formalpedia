-- Prove2me | Theorems.hex_54.hex_75.Thm_LownerHeinzCore_OperatorAntitoneOn_mono
-- name    : LownerHeinzCore.OperatorAntitoneOn.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:08.30742+00:00
-- url     : https://prove2.me/theorems/5475a90c-27dd-5add-b459-fdd97f5433c5
-- title:
--   Operator Antitone On: mono
-- statement:
--   Operator antitonicity on `t` restricts to any subset `s ⊆ t`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L371-L374
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L371-L374

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
omit [StarOrderedRing 𝓐] [Nontrivial 𝓐]

theorem LownerHeinzCore.OperatorAntitoneOn.mono {s t : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorAntitoneOn (𝓐 := 𝓐) t f) (hst : s ⊆ t) :
    OperatorAntitoneOn (𝓐 := 𝓐) s f := by sorry
