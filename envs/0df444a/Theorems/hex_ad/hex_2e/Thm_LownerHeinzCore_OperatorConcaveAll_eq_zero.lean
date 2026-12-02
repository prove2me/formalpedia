-- Prove2me | Theorems.hex_ad.hex_2e.Thm_LownerHeinzCore_OperatorConcaveAll_eq_zero
-- name    : LownerHeinzCore.OperatorConcaveAll.eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:55:30.769147+00:00
-- url     : https://prove2.me/theorems/ad2e0965-75da-5065-ad14-ff2369c16dca
-- title:
--   Operator Concave All: eq zero
-- statement:
--   Uniform unrestricted operator concavity forces the zero function.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/GlobalDegeneracy.lean#L94-L96
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/GlobalDegeneracy.lean#L94-L96

import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
set_option autoImplicit true
open CFC
open LownerHeinzCore
universe u
open scoped ComplexOrder

theorem LownerHeinzCore.OperatorConcaveAll.eq_zero {f : ℝ → ℝ} (hf : OperatorConcaveAll.{u} f) : f = 0 := by sorry
