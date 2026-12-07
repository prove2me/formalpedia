-- Prove2me | Theorems.hex_64.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_RT_Move_tensor_insert
-- name    : GlobalTheory.CompanionTheory.Ar.RT.Move.tensor_insert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:25:50.893209+00:00
-- url     : https://prove2.me/theorems/641b4d5c-35a0-5a6c-92a3-fdb2a352c0a4
-- title:
--   Move: tensor insert
-- statement:
--   The Move construction uses the tensor insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ExistsNhdsInvariant.lean#L311-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ExistsNhdsInvariant.lean#L311-L357

import Mathlib
import Definitions.hex_4e.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_EdgesRouteSmall
import Definitions.hex_8d.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsSplitPlaceOutsideStatement
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_20.hex_91.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsNhdsInvariant
import Theorems.hex_7c.hex_3f.Thm_Formalism_L2_Col_WmSchw_insert
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open Formalism.IndefR.Mult IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.CompanionTheory.Ar.RT
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Geo Chars Rep RealMaps FinMaps IsMatched IsTriple IsConst Match PolMatch OneConst Coinv ThetaIntegralsAgree IsRealMaps IsFinMaps RealQuot IsZetaAt At)
open GlobalTheory.WeilM (SB pureA)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RT GlobalTheory.CompanionTheory.Ar.RT.Move
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.Ar.RT.Move.tensor_insert {ι Q : Type} [DecidableEq ι] {Mo : ι → Type} [∀ i, AddCommGroup (Mo i)] [∀ i, Module ℂ (Mo i)]
    [AddCommGroup Q] [Module ℂ Q] (T : Finset ι) (v : ι) (ξ : Mo v) {m m' : ℕ}
    (a : Fin m → Q) (b : Fin m → ∀ i, Mo i) (a' : Fin m' → Q) (b' : Fin m' → ∀ i, Mo i)
    (hb : v ∉ T → ∀ i, b i v = ξ) (hb' : v ∉ T → ∀ j, b' j v = ξ)
    (h : ∑ i, a i ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ fun w : T => b i w) =
      ∑ j, a' j ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ fun w : T => b' j w)) :
    ∑ i, a i ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ fun w : (insert v T : Finset ι) => b i w) =
      ∑ j, a' j ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ fun w : (insert v T : Finset ι) => b' j w) := by sorry
