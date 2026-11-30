-- Prove2me | Theorems.hex_ad.hex_14.Thm_GlobalTheory_FramePartialLawTwo_units_cancel
-- name    : GlobalTheory.FramePartialLawTwo.units_cancel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:35:06.711692+00:00
-- url     : https://prove2.me/theorems/ad141c87-9c98-5550-b939-6f6e7aacd5a8
-- title:
--   Frame Partial Law Two: units cancel
-- statement:
--   The Frame Partial Law Two construction uses the units cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameSecondPartialLawIffPullback.lean#L207-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameSecondPartialLawIffPullback.lean#L207-L212

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSecondPartialLawIffPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FramePartialLawTwo

theorem GlobalTheory.FramePartialLawTwo.units_cancel {U : Type} [CommGroup U] (g p q r p₀₁₂ p₁₂ p₀₁ p₀₂ p₀ p₁ p₂ o : U) :
    g * ((p₀₁₂ * p₀⁻¹ * p₁₂⁻¹ * o * p) * ((p₀₁ * p₀⁻¹ * p₁⁻¹ * o * q)⁻¹ * (p₀₂ * p₀⁻¹ * p₂⁻¹ * o * r)⁻¹)) =
      (p₀₁₂ * p₁₂⁻¹ * p₀₁⁻¹ * p₀₂⁻¹ * p₁ * p₂ * p₀ * o⁻¹) * (g * (p * (q⁻¹ * r⁻¹))) := by sorry
