-- Prove2me | Theorems.hex_82.hex_45.Thm_P2M_GlobalTheory_SW_DblPair_den__eq_15aa2e8eebd6
-- name    : P2M_GlobalTheory_SW_DblPair_den__eq_15aa2e8eebd6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:33.453819+00:00
-- url     : https://prove2.me/theorems/82454c7e-4126-52de-be94-5a0d4d09b6b5
-- title:
--   P2 M Global Theory SW Dbl Pair den  eq 15aa2e8eebd6: P2 M Global Theory SW Dbl Pair den  eq 15aa2e8eebd6
-- statement:
--   The P2 M Global Theory SW Dbl Pair den  eq 15aa2e8eebd6 construction uses the P2 M Global Theory SW Dbl Pair den  eq 15aa2e8eebd6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L38-L45

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPair
variable {r : ℕ}
variable {G Gi P x₁ x₂ g₁ g₂ u₁ u₂ : Matrix (Fin r) (Fin r) ℂ} {c : ℂ}

theorem P2M_GlobalTheory_SW_DblPair_den__eq_15aa2e8eebd6 (k₁ k₂ p : Matrix (Fin r) (Fin r) ℂ) (hc : c ≠ 0) :
    (c • (G * (1 - (2 : ℂ) • p))) * ((2 * -c)⁻¹ • ((k₁ - k₂) * Gi)) +
      (2 : ℂ)⁻¹ • (G * ((k₁ + k₂) * Gi)) = G * (p * k₁ + (1 - p) * k₂) * Gi := by sorry

alias «GlobalTheory».«SW».«DblPair».«den'_eq» := P2M_GlobalTheory_SW_DblPair_den__eq_15aa2e8eebd6
