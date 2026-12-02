-- Prove2me | Theorems.hex_c1.hex_04.Thm_LownerHeinzCore_OperatorConvexOn_mono
-- name    : LownerHeinzCore.OperatorConvexOn.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:07.651242+00:00
-- url     : https://prove2.me/theorems/c1048443-24d1-552d-b3fa-5926f358d27f
-- title:
--   Operator Convex On: mono
-- statement:
--   Operator convexity on `t` restricts to any subset `s ⊆ t`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L378-L381
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L378-L381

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

theorem LownerHeinzCore.OperatorConvexOn.mono {s t : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorConvexOn (𝓐 := 𝓐) t f) (hst : s ⊆ t) :
    OperatorConvexOn (𝓐 := 𝓐) s f := by sorry
