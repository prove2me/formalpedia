-- Prove2me | Theorems.hex_d4.hex_ba.Thm_LownerHeinzCore_OperatorConcave_eq_zero_of_nontrivial
-- name    : LownerHeinzCore.OperatorConcave.eq_zero_of_nontrivial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:22.113818+00:00
-- url     : https://prove2.me/theorems/d4ba97c8-84c4-5bd5-98c2-3722c0b34059
-- title:
--   Operator Concave: eq zero of nontrivial
-- statement:
--   The unrestricted concavity predicate also forces every value to vanish.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/GlobalDegeneracy.lean#L86-L91
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/GlobalDegeneracy.lean#L86-L91

import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
set_option autoImplicit true
open CFC
open LownerHeinzCore
universe u
open scoped ComplexOrder

theorem LownerHeinzCore.OperatorConcave.eq_zero_of_nontrivial
    {𝓐 : Type u} [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐]
    {f : ℝ → ℝ} (hf : OperatorConcave (𝓐 := 𝓐) f) : ∀ x, f x = 0 := by sorry
