-- Prove2me | Theorems.hex_64.hex_db.Thm_LownerHeinzCore_OperatorConvexOnAll_operatorConvexOn
-- name    : LownerHeinzCore.OperatorConvexOnAll.operatorConvexOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:21.468867+00:00
-- url     : https://prove2.me/theorems/64dbe0e1-3292-5872-9080-41dcd77ea909
-- title:
--   Operator Convex On All: operator Convex On
-- statement:
--   Specialize `OperatorConvexOnAll` to a single ambient algebra.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L429-L433
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L429-L433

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
omit 𝓐 [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐]

theorem LownerHeinzCore.OperatorConvexOnAll.operatorConvexOn {s : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorConvexOnAll.{u} s f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorConvexOn (𝓐 := 𝓑) s f := by sorry
