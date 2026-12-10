-- Prove2me | Theorems.hex_54.hex_1a.Thm_GlobalTheory_ArcExt_levelRep_pull
-- name    : GlobalTheory.ArcExt.levelRep_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T08:47:05.173316+00:00
-- url     : https://prove2.me/theorems/541a85c9-d113-5725-aa64-fceb011c4655
-- title:
--   Arc Ext: level Rep pull
-- statement:
--   The Arc Ext construction uses the level Rep pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrArcExtensionMonoBase.lean#L262-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrArcExtensionMonoBase.lean#L262-L365

import Mathlib
import Definitions.hex_7e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelReps
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Definitions.hex_61.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsCdvrFiniteExtension
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodForm
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_9f.hex_1f.Def_Development_AbelianVarietyTheory_Counterexamples_UniqueMatching_ExistsUniqueMatch
import Definitions.hex_11.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionMonoBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_7e.hex_23.Thm_GlobalTheory_LevelExpansion_val_comp
import Theorems.hex_6f.hex_70.Thm_GlobalTheory_TauTwist_QkRel_qkExt
import Theorems.hex_1c.hex_24.Thm_GlobalTheory_TorusGrading_val_comp
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_c5.hex_77.Thm_GlobalTheory_ZH_RatModel_IsHom_val_comp
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_8d.hex_ba.Thm_ReciprocityTheory_AnForm_R_val_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ArcExt
open GlobalTheory.TorusExt GlobalTheory.QkNumberField GlobalTheory.ArcPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
set_option maxHeartbeats 1600000

theorem GlobalTheory.ArcExt.levelRep_pull (Y : Model Xo c β) [Mono (spMap β)] (T T' : CDVR) (g : T.V →+* T'.V) {y : Sp T.V ⟶ Y.X}
    {z : Sp T.Fr ⟶ Xo.XF c} (hz : z ≫ Y.j = jK T.V ≫ y) {t : SAB H (Sp T.V)} (m : SABMap t Y.t y)
    (P : PELUnif (maximalIdeal T.V) t) (hP : P.TorsionIso) {t' : SAB H (Sp T'.V)}
    (P' : PELUnif (maximalIdeal T'.V) t') (hP' : P'.TorsionIso) (hD : IsPullDeg g P.D.toPre P'.D.toPre)
    (bc : t'.G ≅ (Over.pullback (specOf g)).obj t.G) (mbc : IsMonHom bc.hom) (hU : IsPullUnif g hD bc P.U P'.U)
    (m' : SABMap t' Y.t (spMap g ≫ y)) (hm' : m'.φ = bc.hom.left ≫ pullback.fst t.G.hom (specOf g) ≫ m.φ)
    {Ω : Type} [Field Ω] [Algebra T.Fr Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic T.Fr Ω]
    (M : IntermediateField T.Fr Ω) (κ : M →+* T'.Fr)
    (hκ : ∀ v, κ (algebraMap T.Fr M (algebraMap T.V T.Fr v)) = algebraMap T'.V T'.Fr (g v))
    {k : ℕ} (hk : 1 ≤ k)
    (hM : ∀ q : QkPt P.D.toPre Ω k, ∃ z₀ : QkPt P.D.toPre M k,
      qkExt P.D.tau_bimult M.val.toRingHom (val_comp M) z₀ = q)
    {σ : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G} (hσ : σ ^ k = 1) :
    LevelRep Y (spMap g ≫ y) t' m' P' k σ := by sorry
