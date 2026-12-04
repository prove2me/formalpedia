-- Prove2me | Theorems.hex_4d.hex_3c.Thm_PositivityTheory_Xgn_AnalyticTypeDefinition_exists_matrix
-- name    : PositivityTheory.Xgn.AnalyticTypeDefinition.exists_matrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:17:01.345413+00:00
-- url     : https://prove2.me/theorems/4d3c6530-0adb-56c1-b3c2-605e3ecdd297
-- title:
--   Analytic Type Definition: exists matrix
-- statement:
--   The Analytic Type Definition construction uses the exists matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/AnalyticTypeDefinition.lean#L19-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/AnalyticTypeDefinition.lean#L19-L63

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_01.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFrameOne
import Definitions.hex_85.hex_91.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KahlerFormsOverSubalgebraClosureProperties
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_84.hex_ae.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieMultIffExistsFrame
import Definitions.hex_d5.hex_45.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AnalyticTypeDefinition
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open scoped TensorProduct
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.AnalyticTypeDefinition

theorem PositivityTheory.Xgn.AnalyticTypeDefinition.exists_matrix {E : Type} [Field E] [NumberField E] {La : Type} [AddCommGroup La] [Module (𝓞 E) La]
    [Module.Finite (𝓞 E) La] [Module.Projective (𝓞 E) La] {I : Type} [Fintype I] [DecidableEq I] (e : I → La)
    (he : LinearIndependent (𝓞 E) e) (hc : Fintype.card I = Module.finrank (𝓞 E) La) (gam : La →ₗ[𝓞 E] La) :
    ∃ A : Matrix I I E, A.det = LinearMap.det (gam.baseChange E) ∧
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (τ : E →+* ℂ) (φ : La →+ M),
        (∀ (a : 𝓞 E) x, φ (a • x) = τ (a : E) • φ x) → ∀ m, φ (gam (e m)) = ∑ n, τ (A m n) • φ (e n) := by sorry
