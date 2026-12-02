-- Prove2me | Theorems.hex_db.hex_09.Thm_LownerHeinzCore_operatorAntitone_iff_operatorMonotone_neg
-- name    : LownerHeinzCore.operatorAntitone_iff_operatorMonotone_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:11.992601+00:00
-- url     : https://prove2.me/theorems/db098b1d-4d44-5563-a254-e0aa40371a28
-- title:
--   Lowner Heinz Core: operator Antitone iff operator Monotone neg
-- statement:
--   `f` is operator antitone iff `-f` is operator monotone.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L341-L348
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L341-L348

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

theorem LownerHeinzCore.operatorAntitone_iff_operatorMonotone_neg (f : ℝ → ℝ) :
    OperatorAntitone (𝓐 := 𝓐) f ↔ OperatorMonotone (𝓐 := 𝓐) (fun x ↦ -f x) := by sorry
