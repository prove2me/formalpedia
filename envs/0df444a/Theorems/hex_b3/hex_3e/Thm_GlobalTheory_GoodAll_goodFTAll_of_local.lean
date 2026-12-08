-- Prove2me | Theorems.hex_b3.hex_3e.Thm_GlobalTheory_GoodAll_goodFTAll_of_local
-- name    : GlobalTheory.GoodAll.goodFTAll_of_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T22:12:53.61918+00:00
-- url     : https://prove2.me/theorems/b33e48de-450e-5c8f-b651-8299d96b91fe
-- title:
--   Good All: good FTAll of local
-- statement:
--   The Good All construction uses the good FTAll of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelsOfDepthZero.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelsOfDepthZero.lean#L17-L26

import Mathlib
import Definitions.hex_17.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTypePlaceCompletionIdentStatement
import Definitions.hex_06.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsClassMapCorrespondenceStatement
import Definitions.hex_d5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTypeComponentsStatement
import Definitions.hex_8f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSupportCompatibleStatement
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentStarCompatibleOfLabellingAgreeStatement
import Definitions.hex_0e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateTypeVectorStatement
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_90.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelsOfDepthZero
import Theorems.hex_3d.hex_98.Thm_Formalism_HN_satR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.GoodAll

theorem GlobalTheory.GoodAll.goodFTAll_of_local : Green → GlobalTheory.Published.ZelevinskyPolynomialRing → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut) (Rw : GlobalTheory.HeightCounting.RowSide D) (rep : D.what₂.FT → NG.FinTyp D.host.E D.R.r) (L : ∀ k, LabelDatum (D.host.g k)), GlobalTheory.HeightCounting.RowTrue hL D rep (fun σ w => T.e w (Rw.locR σ w)) Rw.satR → GlobalTheory.HeightCounting.RowDepth D rep → LabTie D L → (∀ k, TameGen.DepthZeroCuspidal (D.host.g k)) → (∀ (I : Ident D) rc, IsRc hL T I rc → ∀ k v, TameGen.TameParam (L k) (fun a => D.naut.inePol a (D.ntypes.tg k v)) (fun π : Supp.GLRep _ => rc k v π.1 π.2)) → (∀ (I : Ident D) cp, IsComp I rep cp → ∀ σ, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ (G0g D.nd) V) (W : Submodule ℂ V) (x : V), (∀ k v, GlobalTheory.GoodTypes.ConjIn ρ W (GlobalTheory.GoodTypes.facHom D k v) (cp σ k v).ρ) ∧ x ≠ 0 ∧ (∀ a, ρ.asAlgebraHom a x ∈ W) ∧ ρ.asAlgebraHom D.ntypes.e0 x = x) → GoodFTAll D := by sorry
