-- Prove2me | Theorems.hex_aa.hex_50.Thm_GlobalTheory_ExportSeries_sum_univCoef_eq_prim
-- name    : GlobalTheory.ExportSeries.sum_univCoef_eq_prim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:16.431858+00:00
-- url     : https://prove2.me/theorems/aa5054ec-f72e-557f-8a88-d8967ba61eea
-- title:
--   Export Series: sum univ Coef eq prim
-- statement:
--   The Export Series construction uses the sum univ Coef eq prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumUniversalDeterminantDatumCoeffEqPrimitive.lean#L8-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumUniversalDeterminantDatumCoeffEqPrimitive.lean#L8-L56

import Mathlib
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
import Definitions.hex_ff.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardSubspacesSupEqTop
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumUniversalDeterminantDatumCoeffEqPrimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ExportSeries
open GlobalTheory GlobalTheory.ExportSeries

theorem GlobalTheory.ExportSeries.sum_univCoef_eq_prim : ∀ (k C : Type) [Field k] [Finite k] [AddCommGroup C] [Fintype C] (r n : ℕ), r ≤ n →
    ∀ (β : DetBases k r n) (κ : kˣ →* Multiplicative C) (y : Matrix (Fin r) (Fin n) k), ∑ c, univCoef β κ c y = prim y := by sorry
