-- Prove2me | Theorems.hex_c7.hex_cb.Thm_GlobalTheory_T_sum_universalDeterminantDatumCoeff_eq_primitive
-- name    : GlobalTheory.T.sum_universalDeterminantDatumCoeff_eq_primitive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:50:35.155887+00:00
-- url     : https://prove2.me/theorems/c7cb4efd-0b2e-5c71-921a-b21540e5e785
-- title:
--   T: sum universal Determinant Datum Coeff eq primitive
-- statement:
--   The T construction uses the sum universal Determinant Datum Coeff eq primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumUniversalDeterminantDatumCoeffEqPrimitiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumUniversalDeterminantDatumCoeffEqPrimitiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumUniversalDeterminantDatumCoeffEqPrimitive
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
import Definitions.hex_ff.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardSubspacesSupEqTop
import Definitions.hex_b1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumUniversalDeterminantDatumCoeffEqPrimitiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ExportSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_universalDeterminantDatumCoeff_eq_primitive : ∀ (k C : Type) [Field k] [Finite k] [AddCommGroup C] [Fintype C] (r n : ℕ), r ≤ n → ∀ (β : DetBases k r n) (κ : kˣ →* Multiplicative C) (y : Matrix (Fin r) (Fin n) k), ∑ c, univCoef β κ c y = prim y := by sorry
