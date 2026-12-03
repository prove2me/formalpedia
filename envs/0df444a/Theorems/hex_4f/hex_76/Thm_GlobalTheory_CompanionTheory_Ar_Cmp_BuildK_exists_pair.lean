-- Prove2me | Theorems.hex_4f.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_exists_pair
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.BuildK.exists_pair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:03:08.995786+00:00
-- url     : https://prove2.me/theorems/4f76ce8e-04ae-5bcc-9b14-5e824e6b9530
-- title:
--   Build K: exists pair
-- statement:
--   The Build K construction uses the exists pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/CmpBuild.lean#L149-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/CmpBuild.lean#L149-L160

import Mathlib
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_b9.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockExtensionArithVar
import Definitions.hex_8e.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineIsomorphismGroupoidLawsStatement
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LineIsomorphismDefectFunctionStatement
import Definitions.hex_fd.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompatStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_e8.hex_ec.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RCombine
import Definitions.hex_15.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCoversComplexPointsStatement
import Definitions.hex_14.hex_58.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_DenseNonvan
import Definitions.hex_02.hex_08.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CmpBuild
import Theorems.hex_5f.hex_f7.Thm_PositivityTheory_UnitarySelfGeneration_IDef_exists_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.BuildK
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]

theorem GlobalTheory.CompanionTheory.Ar.Cmp.BuildK.exists_pair {P : Ideal (MRing ι)} {f g : MRing ι} (h : UnitRatio P f g) {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts P) : ∃ u w : MRing ι, u * f - w * g ∈ P ∧ evC z u ≠ 0 := by sorry
