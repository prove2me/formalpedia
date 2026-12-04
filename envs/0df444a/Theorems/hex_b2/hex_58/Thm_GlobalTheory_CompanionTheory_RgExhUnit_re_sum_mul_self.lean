-- Prove2me | Theorems.hex_b2.hex_58.Thm_GlobalTheory_CompanionTheory_RgExhUnit_re_sum_mul_self
-- name    : GlobalTheory.CompanionTheory.RgExhUnit.re_sum_mul_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:04:57.300046+00:00
-- url     : https://prove2.me/theorems/b2586682-555c-5930-baa1-4ae7144b667e
-- title:
--   Rg Exh Unit: re sum mul self
-- statement:
--   The Rg Exh Unit construction uses the re sum mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CasApplyOfScalChar.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CasApplyOfScalChar.lean#L29-L33

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_23.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TraceElementsActByGelfandValues
import Definitions.hex_2e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfValTwoEqCvalR
import Definitions.hex_e4.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasApplyOfScalChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Formalism.REAL (GlRel IsUnitary KHighest Cas etr epow)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhUnit

theorem GlobalTheory.CompanionTheory.RgExhUnit.re_sum_mul_self {n : ℕ} (χ : Fin n → ℂ) :
    (∑ a, χ a * χ a).re = ∑ a, ((χ a).re ^ 2 - (χ a).im ^ 2) := by sorry
