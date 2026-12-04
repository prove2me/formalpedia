-- Prove2me | Theorems.hex_b1.hex_16.Thm_GlobalTheory_ArcInputCompare_typings_agree
-- name    : GlobalTheory.ArcInputCompare.typings_agree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:26.084748+00:00
-- url     : https://prove2.me/theorems/b1167552-995b-5d8c-b871-cd93b8e88fba
-- title:
--   Arc Input Compare: typings agree
-- statement:
--   The Arc Input Compare construction uses the typings agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/InjectiveOfIsAlgebraic.lean#L529-L553
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/InjectiveOfIsAlgebraic.lean#L529-L553

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a9.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TateUniformizationInput
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_cf.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_WeilQkPairingExistsUniqueTorus
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_67.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_MemOfPowEqInt
import Definitions.hex_d6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfIsAlgebraic
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ArcInputCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.ArcInputCompare.typings_agree (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) :
    (∀ (R : Type) [CommRing R] [IsDomain R] (P : DegPre R) [Module (𝓞 E) P.X]
      (oa : letI := H.starRing; P.OAct (𝓞 E)) (F : Type) [Field F] [Algebra (FractionRing R) F],
      (P.TauBimult → (∀ I : TateIsoQ D P oa F, ∃ J : TateUniformizationInput.QTateIso D oa F, SameIso I J) ∧
        (∀ J : TateUniformizationInput.QTateIso D oa F, ∃ I : TateIsoQ D P oa F, SameIso I J) ∧
        ∀ (l : Level H) (lv lv' : TateUniformizationInput.QLevel D l oa F),
          (∀ v ∈ halfLat D l, QkPt.Equiv P F (lv.eta v) (lv'.eta v)) → ∀ v, QkPt.Equiv P F (lv.eta v) (lv'.eta v)) ∧
      (CharZero F → ∀ ρ : F, (letI := H.starRing
        ∀ τ : 𝓞 E →+* F, ∃ n, LieMult (ofRingAct oa.onB.toRingAct)
          (spMap ((algebraMap (FractionRing R) F).comp (algebraMap R _))) τ n ∧
          n + Module.finrank (𝓞 E) P.X = open Classical in if τ H.rt = ρ then D.p else D.q) ↔
        TateUniformizationInput.GtDetCond D oa F ρ)) ∧
    ∀ (l : Level H) (c : Coeff l) (O' : Type) [CommRing O'] [IsDomain O'],
      (∀ (O : Type) [CommRing O] (β : O →+* c.F) (b : O →+* O'),
        (∀ x : TateUniformizationInput.ArcInput D c β O' b, ∃ a : ArcIn D l β O' b,
          coreOfArcIn a = coreOfInput x ∧ HEq a.eta x.lev.eta) ∧
        (GoodBase β b → Set.range (coreOfArcIn (D := D) (β := β) (b := b)) =
          Set.range (coreOfInput (D := D) (β := β) (b := b)))) ∧
      (CharZero O' → ∀ (W : ValuationSubring ℂ) (b : c.V W →+* O'), GoodBase (c.V W).subtype b) ∧
      ∀ b : c.F →+* O', GoodBase (RingHom.id c.F) b := by sorry
