-- Prove2me | Theorems.hex_98.hex_4c.Thm_GlobalTheory_QuotGlue_exists_restrict
-- name    : GlobalTheory.QuotGlue.exists_restrict
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:06:29.242482+00:00
-- url     : https://prove2.me/theorems/984ccd0f-fac0-5dac-9c13-58801bc1b99b
-- title:
--   Quot Glue: exists restrict
-- statement:
--   The Quot Glue construction uses the exists restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeQuotientOfOpenCoverReducedBase.lean#L239-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeQuotientOfOpenCoverReducedBase.lean#L239-L258

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_26.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsogOfSurjectiveBaseChange
import Definitions.hex_50.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsogenyPullbackHeckeModuliObject
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientClassifyingMapIsogenyUniqueStatement
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientOfOpenCoverReducedBase
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_WeilMul_exists_restrict
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.QuotGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}

theorem GlobalTheory.QuotGlue.exists_restrict {p : ℕ} {S V T X : Scheme.{0}} {s : S ⟶ Sp (KA l)} {sV : V ⟶ Sp (KA l)} {sT : T ⟶ Sp (KA l)}
    {sX : X ⟶ Sp (KA l)} {o : Ob D l s} {K : Set o.t.G.left} {f : V ⟶ S} {oV a : Ob D l sV} (m : ObjMap oV o f)
    {ψ : oV.t.G ⟶ a.t.G} (hI : IsIsog oV a p ψ) (hK : KerSet ψ (m.cm.F ⁻¹' K)) {u : Ob D l sX} {c : V ⟶ X}
    (n : ObjMap a u c) {g : T ⟶ S} {oT : Ob D l sT} (mT : ObjMap oT o g) (g' : T ⟶ V) (hg : g' ≫ f = g)
    (hs : g' ≫ sV = sT) :
    ∃ (r : oT.t.G.left ⟶ oV.t.G.left) (aT : Ob D l sT) (ψT : oT.t.G ⟶ aT.t.G) (nT : ObjMap aT u (g' ≫ c)),
      r ≫ m.cm.F = mT.cm.F ∧ IsIsog oT aT p ψT ∧ KerSet ψT (mT.cm.F ⁻¹' K) ∧
        ψT.left ≫ nT.cm.F = r ≫ ψ.left ≫ n.cm.F := by sorry
