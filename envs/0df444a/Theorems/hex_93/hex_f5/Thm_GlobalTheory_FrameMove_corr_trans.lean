-- Prove2me | Theorems.hex_93.hex_f5.Thm_GlobalTheory_FrameMove_corr_trans
-- name    : GlobalTheory.FrameMove.corr_trans
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:58.193803+00:00
-- url     : https://prove2.me/theorems/93f5d31d-8304-58c7-86ea-fffc508fed15
-- title:
--   Frame Move: corr trans
-- statement:
--   The Frame Move construction uses the corr trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/IntegralFramesTransportToFramedPoint.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/IntegralFramesTransportToFramedPoint.lean#L37-L41

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_15.hex_99.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffEv
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_af.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralFramedPointDiagonalBiextensionIsoCompatiStatement
import Definitions.hex_bc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AdjointSeriesFramesPullbackStatement
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameAdjointnessSeriesOfPullbackStatement
import Definitions.hex_31.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsFrameGCoefficientRingBaseChangeStatement
import Definitions.hex_91.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFramesCoefficientRingBaseChangeStatement
import Definitions.hex_f8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetPointsUnitLawActionBaseChangeStatement
import Definitions.hex_1c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginBaseChangeStatement
import Definitions.hex_60.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CubeFramesMoveToPullbackTripleStatement
import Definitions.hex_bc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsCubeFramesFromPullbackTripleStatement
import Definitions.hex_3b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsAbelianSchemePullbackUniversalTripleStatement
import Definitions.hex_2a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetPointsUnitLawActionIffPullbackStatement
import Definitions.hex_df.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameFirstPartialLawIffPullbackStatement
import Definitions.hex_c7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSecondPartialLawIffPullbackStatement
import Definitions.hex_35.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginIffPullbackStatement
import Definitions.hex_ec.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidifiedIsoMapsCubicalGeneratorStatement
import Definitions.hex_75.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullbackStatement
import Definitions.hex_33.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralFramesTransportToFramedPoint
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_8b.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_trans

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
open GlobalTheory GlobalTheory.FrameMove

theorem GlobalTheory.FrameMove.corr_trans {Z Y : Scheme.{0}} {L : LB Z} (hL : L.IsLB) {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K'']
    {φ : K → (Y ⟶ Z)} {ε : K → ℤ} {φ' : K' → (Y ⟶ Z)} {ε' : K' → ℤ} {φ'' : K'' → (Y ⟶ Z)} {ε'' : K'' → ℤ}
    {a : LB.Gen (LB.LinComb L φ ε)} {b : LB.Gen (LB.LinComb L φ' ε')} {c : LB.Gen (LB.LinComb L φ'' ε'')}
    (h : LB.Gen.Corr L φ ε φ' ε' a b) (h' : LB.Gen.Corr L φ' ε' φ'' ε'' b c) : LB.Gen.Corr L φ ε φ'' ε'' a c := by sorry
