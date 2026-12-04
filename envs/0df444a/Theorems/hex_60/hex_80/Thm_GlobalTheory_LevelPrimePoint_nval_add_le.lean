-- Prove2me | Theorems.hex_60.hex_80.Thm_GlobalTheory_LevelPrimePoint_nval_add_le
-- name    : GlobalTheory.LevelPrimePoint.nval_add_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:17:33.501947+00:00
-- url     : https://prove2.me/theorems/60800176-e923-5e64-b6c7-f7fa321f9ae5
-- title:
--   Level Prime Point: nval add le
-- statement:
--   The Level Prime Point construction uses the nval add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaGeneratorsLeastValueOverLevelPrime.lean#L166-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaGeneratorsLeastValueOverLevelPrime.lean#L166-L179

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_cf.hex_c1.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeMin
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonNCongr
import Definitions.hex_56.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinorStProdRange
import Definitions.hex_65.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueTranslatePullbackEqGeneratorStatement
import Definitions.hex_8a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAlgClosedValuedFieldOverCompleteDVRStatement
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthBelowOneOfHodgeTateChartFormStatement
import Definitions.hex_12.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsProductDataCopiesTrivialisationValuationStatement
import Definitions.hex_8b.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointStatementsOnCopiesHoldStatement
import Definitions.hex_3d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyTateIsometryIntegralFramedPointChartStatement
import Definitions.hex_38.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaGeneratorsLeastValueOverLevelPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
open GlobalTheory GlobalTheory.LevelPrimePoint

theorem GlobalTheory.LevelPrimePoint.nval_add_le (T : CDVR) (ϖ : T.V) (hϖ : Irreducible ϖ) (F : Type) [Field F] [Algebra T.Fr F]
    (v : AddValuation F (WithTop ℚ)) (hv : ValOver ϖ F v) (ε : F) (hε : 0 ≤ v ε) (A x : T.Fr) (ρ : ℚ)
    (h : v (ε * algebraMap T.Fr F A * algebraMap T.Fr F x) ≤ (ρ : WithTop ℚ)) (B : ℝ) (hB : (ρ : ℝ) ≤ B) (e : ℕ) :
    nval T.V e x + nval T.V e A ≤ ((B / e : ℝ) : EReal) := by sorry
