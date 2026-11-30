-- Prove2me | Theorems.hex_78.hex_8e.Thm_P2M_GlobalTheory_CompanionTheory_Hodge_FirstCohomologyVectorBundle_vb_of_bijective__985c0bb3ae7f
-- name    : P2M_GlobalTheory_CompanionTheory_Hodge_FirstCohomologyVectorBundle_vb_of_bijective__985c0bb3ae7f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:11.24601+00:00
-- url     : https://prove2.me/theorems/788e852a-67cb-565f-969d-4783c17b2040
-- title:
--   P2 M Global Theory Companion Theory Hodge First Cohomology Vector Bundle vb of bijective  985c0bb3ae7f: P2 M Global Theory Companion Theory Hodge First Cohomology Vector Bundle vb of bijective  985c0b
-- statement:
--   The P2 M Global Theory Companion Theory Hodge First Cohomology Vector Bundle vb of bijective  985c0bb3ae7f construction uses the P2 M Global Theory Companion Theory Hodge First Cohomology Vector Bundle vb of bijective  985c0bb3ae7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyVectorBundleRank.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyVectorBundleRank.lean#L36-L43

import Mathlib
import Definitions.hex_ac.hex_37.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_IsPullbackH2Structure
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_11.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyVectorBundleRank
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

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

theorem P2M_GlobalTheory_CompanionTheory_Hodge_FirstCohomologyVectorBundle_vb_of_bijective__985c0bb3ae7f {R : Type} [CommRing R] {C C' : Type} [Category.{0} C] [Category.{0} C']
    {F : C ⥤ CommAlgCat.{0} R} {F' : C' ⥤ CommAlgCat.{0} R} (m : CoefMap (RingHom.id R) F F')
    (h1 : Function.Bijective m.pull1) {n : ℕ} (h : VB R (H1 F') n) : VB R (H1 F) n := by sorry

alias «GlobalTheory».«CompanionTheory».«Hodge».«FirstCohomologyVectorBundle».«vb_of_bijective'» := P2M_GlobalTheory_CompanionTheory_Hodge_FirstCohomologyVectorBundle_vb_of_bijective__985c0bb3ae7f
