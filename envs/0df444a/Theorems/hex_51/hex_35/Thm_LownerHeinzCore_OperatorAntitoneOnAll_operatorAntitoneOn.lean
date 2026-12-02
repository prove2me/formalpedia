-- Prove2me | Theorems.hex_51.hex_35.Thm_LownerHeinzCore_OperatorAntitoneOnAll_operatorAntitoneOn
-- name    : LownerHeinzCore.OperatorAntitoneOnAll.operatorAntitoneOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:08.682172+00:00
-- url     : https://prove2.me/theorems/5135063b-940c-5ab6-b573-c4bc10305c8b
-- title:
--   Operator Antitone On All: operator Antitone On
-- statement:
--   Specialize `OperatorAntitoneOnAll` to a single ambient algebra.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L414-L418
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L414-L418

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

theorem LownerHeinzCore.OperatorAntitoneOnAll.operatorAntitoneOn {s : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorAntitoneOnAll.{u} s f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorAntitoneOn (𝓐 := 𝓑) s f := by sorry
