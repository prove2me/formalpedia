-- Prove2me | Theorems.hex_d7.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_hodgeInnerProduct_transfer
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeUnique.hodgeInnerProduct_transfer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:59:39.327067+00:00
-- url     : https://prove2.me/theorems/d7a5b85f-22c3-570c-9330-037dbc2ba8d6
-- title:
--   Hodge Unique: hodge Inner Product transfer
-- statement:
--   The Hodge Unique construction uses the hodge Inner Product transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductPullbackUnique.lean#L485-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductPullbackUnique.lean#L485-L494

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppellHumbertDataEqOfLbIsoPowPull
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfSumEmbeddingSmul
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
import Definitions.hex_a4.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUnique
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeUnique
open GlobalTheory.TangentOrigin ReciprocityTheory.ChartRestriction.G.TB.ValAt
variable {X X' : Scheme.{0}} {G : Over X} {G' : Over X'} [GrpObj G] [GrpObj G'] {L : LB G.left} {L' : LB G'.left}
  {z : Sp ℂ ⟶ X} {z' : Sp ℂ ⟶ X'} {v w : epsAt z ⟶ G} {v' w' : epsAt z' ⟶ G'} {c : ℂ}

theorem GlobalTheory.CompanionTheory.Ar.HodgeUnique.hodgeInnerProduct_transfer (hL' : L'.IsLB) (hv : IsTanAt G' z' v') (hw : IsTanAt G' z' w') (h : HodgeIP G L z v w c)
    (H : ∀ (A : Over (Sp ℂ)) [GrpObj A] (φ : A.left ⟶ G.left), IsGrpPullback A G z φ →
      ∃ φ' : A.left ⟶ G'.left, IsGrpPullback A G' z' φ' ∧ LBIso (L.pull φ) (L'.pull φ') ∧
        (∀ x : epsR ℂ ⟶ A, x.left ≫ φ = v.left → x.left ≫ φ' = v'.left) ∧
        ∀ x : epsR ℂ ⟶ A, x.left ≫ φ = w.left → x.left ≫ φ' = w'.left) :
    HodgeIP G' L' z' v' w' c := by sorry
