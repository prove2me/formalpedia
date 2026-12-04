-- Prove2me | Theorems.hex_d6.hex_13.Thm_GlobalTheory_EtaVal_mul_le_of_forall_rat_le
-- name    : GlobalTheory.EtaVal.mul_le_of_forall_rat_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:38:17.828754+00:00
-- url     : https://prove2.me/theorems/d613bd60-e64a-5783-8ae3-67de9a229fd7
-- title:
--   Eta Val: mul le of forall rat le
-- statement:
--   The Eta Val construction uses the mul le of forall rat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/CardMulPhiLeValuationProductForm.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/CardMulPhiLeValuationProductForm.lean#L34-L43

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_07.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLevGrpAndSpan
import Definitions.hex_fd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaNullValueExistsUniqueNaturalLinear
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_c3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EtaValAtExistsUniqueNatural
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionIsoOfLinearUniformisationTriple
import Definitions.hex_d3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_LeValuationOddLevelThetaConstantIntegralExpansioStatement
import Definitions.hex_03.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsExpansionNonnegStatement
import Definitions.hex_be.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsAbelianSectionOfUniversalFibreSectionStatement
import Definitions.hex_41.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_FibPointsMulEquivStatement
import Definitions.hex_50.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormalisedThetaConstantOfUniversalOriginValueStatement
import Definitions.hex_29.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsFibIntThStatement
import Definitions.hex_ff.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsHeisenbergLiftsSpanLatticeClassesStatement
import Definitions.hex_59.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_SumCosetMinGePhiCDivSqStatement
import Definitions.hex_0b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsValuationClosureStatement
import Definitions.hex_b0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CardMulLeAddValEtaExprStatement
import Definitions.hex_62.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CardMulPhiLeValuationProductForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EtaVal

theorem GlobalTheory.EtaVal.mul_le_of_forall_rat_le (N : ℕ) (hN : 0 < N) (x : ℝ) (a : ℤ)
    (h : ∀ q : ℚ, (q : ℝ) ≤ x → (N : ℚ) * q ≤ (a : ℚ)) : (N : ℝ) * x ≤ (a : ℝ) := by sorry
