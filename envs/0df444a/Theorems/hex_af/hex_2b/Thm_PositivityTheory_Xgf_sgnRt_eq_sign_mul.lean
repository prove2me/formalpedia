-- Prove2me | Theorems.hex_af.hex_2b.Thm_PositivityTheory_Xgf_sgnRt_eq_sign_mul
-- name    : PositivityTheory.Xgf.sgnRt_eq_sign_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:28:37.336671+00:00
-- url     : https://prove2.me/theorems/af2b30de-dcd1-53cf-8e51-1affa9d5f209
-- title:
--   Xgf: sgn Rt eq sign mul
-- statement:
--   The Xgf construction uses the sgn Rt eq sign mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GRational.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GRational.lean#L18-L20

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_f1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldPointOfCmPeriodLattice
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_d1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCmEllipticCurveWithPeriod
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CmPointClosed
import Definitions.hex_e3.hex_66.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GPureSpan
import Definitions.hex_c1.hex_f2.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgf

theorem PositivityTheory.Xgf.sgnRt_eq_sign_mul {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (b : Bool) :
    sgnRt H b = ((pureTypeSign b : ℤ) : ℂ) * H.rt0 := by sorry
