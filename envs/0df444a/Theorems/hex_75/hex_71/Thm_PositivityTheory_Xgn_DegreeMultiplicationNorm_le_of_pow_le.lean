-- Prove2me | Theorems.hex_75.hex_71.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_le_of_pow_le
-- name    : PositivityTheory.Xgn.DegreeMultiplicationNorm.le_of_pow_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:32.663858+00:00
-- url     : https://prove2.me/theorems/75717dc2-810e-524a-a1a9-7d2f8cbace61
-- title:
--   Degree Multiplication Norm: le of pow le
-- statement:
--   The Degree Multiplication Norm construction uses the le of pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/DegreeMultiplicationNorm.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/DegreeMultiplicationNorm.lean#L65-L71

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZeroStatement
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_95.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPositiveDefiniteQuadraticFormEndomorphisms
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DegreeMultiplicationNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.DegreeMultiplicationNorm
open NumberField

theorem PositivityTheory.Xgn.DegreeMultiplicationNorm.le_of_pow_le {A B K : ℕ} (hB : 1 ≤ B) (h : ∀ k, A ^ k ≤ K * B ^ k) : A ≤ B := by sorry
