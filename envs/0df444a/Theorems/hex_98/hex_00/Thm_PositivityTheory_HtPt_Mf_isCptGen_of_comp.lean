-- Prove2me | Theorems.hex_98.hex_00.Thm_PositivityTheory_HtPt_Mf_isCptGen_of_comp
-- name    : PositivityTheory.HtPt.Mf.isCptGen_of_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:29:37.144662+00:00
-- url     : https://prove2.me/theorems/98003f10-0b0e-47df-82f2-4b64d2c1fc7a
-- title:
--   Mf: is Cpt Gen of comp
-- statement:
--   The Mf construction uses the is Cpt Gen of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MfBase.lean#L120-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MfBase.lean#L120-L137

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueLiftSpecOfIsLocalizationAway
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_64.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfApplyEqGenericPoint
import Definitions.hex_43.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mf
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem PositivityTheory.HtPt.Mf.isCptGen_of_comp {W : Scheme.{0}} (ξ : Sp Ω ⟶ W) (f : W ⟶ X) [SurjectiveOnStalks f]
    (h : IsCptGen (ξ ≫ f)) : IsCptGen ξ := by sorry
