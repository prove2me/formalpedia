-- Prove2me | Theorems.hex_7b.hex_1b.Thm_LownerHeinzCore_OperatorConcaveOnAll_operatorConcaveOn
-- name    : LownerHeinzCore.OperatorConcaveOnAll.operatorConcaveOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:25.040144+00:00
-- url     : https://prove2.me/theorems/7b1bac7f-2dee-5b09-a35c-90cc4dfbefba
-- title:
--   Operator Concave On All: operator Concave On
-- statement:
--   Specialize `OperatorConcaveOnAll` to a single ambient algebra.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L444-L448
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L444-L448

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

theorem LownerHeinzCore.OperatorConcaveOnAll.operatorConcaveOn {s : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorConcaveOnAll.{u} s f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorConcaveOn (𝓐 := 𝓑) s f := by sorry
