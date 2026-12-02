-- Prove2me | Theorems.hex_76.hex_99.Thm_LownerHeinzCore_OperatorConvex_zero
-- name    : LownerHeinzCore.OperatorConvex.zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:55:44.833871+00:00
-- url     : https://prove2.me/theorems/769947fe-c6f4-5195-bc0d-041c26d6f3c2
-- title:
--   Operator Convex: zero
-- statement:
--   The zero function satisfies the unrestricted predicate.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/GlobalDegeneracy.lean#L99-L103
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/GlobalDegeneracy.lean#L99-L103

import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
set_option autoImplicit true
open CFC
open LownerHeinzCore
universe u
open scoped ComplexOrder

theorem LownerHeinzCore.OperatorConvex.zero
    {𝓐 : Type u} [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐] :
    OperatorConvex (𝓐 := 𝓐) (0 : ℝ → ℝ) := by sorry
