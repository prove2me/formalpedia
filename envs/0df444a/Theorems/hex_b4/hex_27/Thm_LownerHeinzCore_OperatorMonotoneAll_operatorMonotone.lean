-- Prove2me | Theorems.hex_b4.hex_27.Thm_LownerHeinzCore_OperatorMonotoneAll_operatorMonotone
-- name    : LownerHeinzCore.OperatorMonotoneAll.operatorMonotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:09.126139+00:00
-- url     : https://prove2.me/theorems/b427b217-ca2d-540f-9ce1-a0a23d459b02
-- title:
--   Operator Monotone All: operator Monotone
-- statement:
--   Specialize `OperatorMonotoneAll` to a single ambient algebra.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L392-L395
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L392-L395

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

theorem LownerHeinzCore.OperatorMonotoneAll.operatorMonotone {f : ℝ → ℝ} (h : OperatorMonotoneAll.{u} f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorMonotone (𝓐 := 𝓑) f := by sorry
