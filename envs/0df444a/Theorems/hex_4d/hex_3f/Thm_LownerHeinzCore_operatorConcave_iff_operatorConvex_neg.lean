-- Prove2me | Theorems.hex_4d.hex_3f.Thm_LownerHeinzCore_operatorConcave_iff_operatorConvex_neg
-- name    : LownerHeinzCore.operatorConcave_iff_operatorConvex_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:08.344564+00:00
-- url     : https://prove2.me/theorems/4d3f6b83-8947-5da0-9143-3262b20bea06
-- title:
--   Lowner Heinz Core: operator Concave iff operator Convex neg
-- statement:
--   `OperatorConcave` is, by definition, `OperatorConvex` of the negated function.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L329-L331
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L329-L331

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

theorem LownerHeinzCore.operatorConcave_iff_operatorConvex_neg (f : ℝ → ℝ) :
    OperatorConcave (𝓐 := 𝓐) f ↔ OperatorConvex (𝓐 := 𝓐) (fun x ↦ -f x) := by sorry
