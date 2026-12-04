-- Prove2me | Theorems.hex_8d.hex_41.Thm_GlobalTheory_CovPull_pullRule_eq
-- name    : GlobalTheory.CovPull.pullRule_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:43:33.336484+00:00
-- url     : https://prove2.me/theorems/8d41415c-e556-5963-98d3-edc9bff1e39d
-- title:
--   Cov Pull: pull Rule eq
-- statement:
--   The Cov Pull construction uses the pull Rule eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPullbackSectionToLevelCover.lean#L120-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPullbackSectionToLevelCover.lean#L120-L127

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_30.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsValueBelow
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RuleBaseChangeSectionValuesSemilinear
import Definitions.hex_62.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTopBaseModel
import Definitions.hex_c9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HolomorphicCuspFormsFramesLeSpanShortThetaReadin
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeClauses
import Definitions.hex_24.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtRedPf
import Definitions.hex_a3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullbackSectionToLevelCover
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameLift
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CovPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n)

theorem GlobalTheory.CovPull.pullRule_eq (f : Rul Xo c) (p : TRing d.c₂.F) (u : FrPt d.Xo₂ d.c₂ p.R) :
    letI := algDn d p.R
    ∀ y : FrPt Xo c p.R, FrOver d u y → pullRule d f p u = evR Xo c f y := by sorry
