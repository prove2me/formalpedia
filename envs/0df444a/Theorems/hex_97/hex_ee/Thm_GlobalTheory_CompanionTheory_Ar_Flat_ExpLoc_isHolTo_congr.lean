-- Prove2me | Theorems.hex_97.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_isHolTo_congr
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc.isHolTo_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:10:23.490485+00:00
-- url     : https://prove2.me/theorems/97ee3a99-ca9d-4b1f-9002-125d65e1cc95
-- title:
--   Exp Loc: is Hol To congr
-- statement:
--   The Exp Loc construction uses the is Hol To congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFamilyExponentialLocally.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFamilyExponentialLocally.lean#L43-L55

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalHolomorphicExponentialChartStatement
import Definitions.hex_2d.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantStatement
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealSheafComapIdealAffineOpenOfIsAffine
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToOfComponents
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_38.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyExponentialLocally
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc.isHolTo_congr {X : Scheme.{0}} {B : Set E} {y y' : E → (Sp ℂ ⟶ X)} (hy : IsHolTo B y)
    (h : ∀ b ∈ B, y' b = y b) : IsHolTo B y' := by sorry
