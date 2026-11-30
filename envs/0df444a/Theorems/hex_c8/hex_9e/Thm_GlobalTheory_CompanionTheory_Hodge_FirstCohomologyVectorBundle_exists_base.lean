-- Prove2me | Theorems.hex_c8.hex_9e.Thm_GlobalTheory_CompanionTheory_Hodge_FirstCohomologyVectorBundle_exists_base
-- name    : GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle.exists_base
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:48:35.674715+00:00
-- url     : https://prove2.me/theorems/c89e5ebf-f05a-5795-8b49-9e247b8b45bb
-- title:
--   First Cohomology Vector Bundle: exists base
-- statement:
--   The First Cohomology Vector Bundle construction uses the exists base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyVectorBundleRank.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyVectorBundleRank.lean#L19-L25

import Mathlib
import Definitions.hex_ac.hex_37.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_IsPullbackH2Structure
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_11.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyVectorBundleRank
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle

theorem GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle.exists_base {R : Type} [CommRing R] (A : Over (Sp R)) [GrpObj A] {g : ℕ} (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) (B : Type) [CommRing B] [Algebra R B] :
    ∃ (A' : Over (Sp B)) (_ : GrpObj A') (φ : A'.left ⟶ A.left), IsAbelianScheme A' ∧
      SmoothOfRelativeDimension g A'.hom ∧ IsPullback φ A'.hom A.hom (spMap (algebraMap R B)) := by sorry
