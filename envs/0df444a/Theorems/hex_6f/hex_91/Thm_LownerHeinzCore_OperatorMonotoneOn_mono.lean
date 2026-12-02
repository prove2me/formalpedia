-- Prove2me | Theorems.hex_6f.hex_91.Thm_LownerHeinzCore_OperatorMonotoneOn_mono
-- name    : LownerHeinzCore.OperatorMonotoneOn.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:08.273621+00:00
-- url     : https://prove2.me/theorems/6f91f4bd-0049-55d4-8412-bb38d916b3b5
-- title:
--   Operator Monotone On: mono
-- statement:
--   Operator monotonicity on `t` restricts to any subset `s ⊆ t`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L364-L367
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L364-L367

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

theorem LownerHeinzCore.OperatorMonotoneOn.mono {s t : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorMonotoneOn (𝓐 := 𝓐) t f) (hst : s ⊆ t) :
    OperatorMonotoneOn (𝓐 := 𝓐) s f := by sorry
