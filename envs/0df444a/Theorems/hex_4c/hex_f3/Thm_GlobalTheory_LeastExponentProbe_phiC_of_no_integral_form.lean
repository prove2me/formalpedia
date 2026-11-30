-- Prove2me | Theorems.hex_4c.hex_f3.Thm_GlobalTheory_LeastExponentProbe_phiC_of_no_integral_form
-- name    : GlobalTheory.LeastExponentProbe.phiC_of_no_integral_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:44:07.185362+00:00
-- url     : https://prove2.me/theorems/4cf39aa4-8bd2-5fe7-89bf-b9a6703f99ba
-- title:
--   Least Exponent Probe: phi C of no integral form
-- statement:
--   The Least Exponent Probe construction uses the phi C of no integral form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/PhiCOfNoIntegralForm.lean#L69-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/PhiCOfNoIntegralForm.lean#L69-L92

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FunctionalValuesNonempty
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PhiCOfNoIntegralForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ModuliIntegralCharts
open GlobalTheory.LeastExponentCompare
open scoped Pointwise
open GlobalTheory GlobalTheory.LeastExponentProbe
variable {E : Type} [Field E] [NumberField E] {cj : E → E}
variable {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]

theorem GlobalTheory.LeastExponentProbe.phiC_of_no_integral_form
    (h : ∀ β : SymB cj Y, (∀ a c, ∃ z : ℤ, (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a c = z) → β = 0) (b : SymB cj Y) :
    phiC cj b = 0 := by sorry
