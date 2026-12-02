-- Prove2me | Theorems.hex_a6.hex_2e.Thm_LownerHeinzCore_operatorAntitoneOn_iff_operatorMonotoneOn_neg
-- name    : LownerHeinzCore.operatorAntitoneOn_iff_operatorMonotoneOn_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:08.270406+00:00
-- url     : https://prove2.me/theorems/a62e42ff-a681-58e7-a033-baaeff7c91a5
-- title:
--   Lowner Heinz Core: operator Antitone On iff operator Monotone On neg
-- statement:
--   `f` is operator antitone on `s` iff `-f` is operator monotone on `s`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L352-L360
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L352-L360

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
omit [Nontrivial 𝓐]

theorem LownerHeinzCore.operatorAntitoneOn_iff_operatorMonotoneOn_neg (s : Set ℝ) (f : ℝ → ℝ) :
    OperatorAntitoneOn (𝓐 := 𝓐) s f ↔ OperatorMonotoneOn (𝓐 := 𝓐) s (fun x ↦ -f x) := by sorry
