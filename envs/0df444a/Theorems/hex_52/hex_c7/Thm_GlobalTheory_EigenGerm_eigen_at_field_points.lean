-- Prove2me | Theorems.hex_52.hex_c7.Thm_GlobalTheory_EigenGerm_eigen_at_field_points
-- name    : GlobalTheory.EigenGerm.eigen_at_field_points
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:39:52.564092+00:00
-- url     : https://prove2.me/theorems/52c74527-7c40-5fa0-aa7d-05598c5b23e9
-- title:
--   Eigen Germ: eigen at field points
-- statement:
--   The Eigen Germ construction uses the eigen at field points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DerivativeCongruenceGermIntegralTranslate.lean#L147-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DerivativeCongruenceGermIntegralTranslate.lean#L147-L224

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Definitions.hex_a5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterEqWeilPairing
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGeStatement
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FnEigenEquationOfForallGeometricPointStatement
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLiftPointTranslationFieldPointStatement
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EigenEquationTranslationKernelGenericFibreStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivativeCongruenceGermIntegralTranslate
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB FGLaw ev pt Dof)
open GlobalTheory.FieldBaseChange (constVal constVal_specMap gs_scal)
open GlobalTheory.JetSer (fnVal IsSer1)

theorem GlobalTheory.EigenGerm.eigen_at_field_points (hL : Laws) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {V : Type}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {t : SAB H (Sp V)} (P : PELUnif (maximalIdeal V) t)
    (F : Type) [Field F] [Algebra (FractionRing V) F] (a : 𝓞 E) {N k : ℕ} (hN : 1 ≤ N) (hk : 4 ≤ k)
    (ha : letI := H.starRing; a * star a = (N : 𝓞 E))
    (mu : LB.Gen (LB.LinComb P.U.LG.L (K := Fin 2) ![𝟙 t.G.left, (t.act.act a).left] ![(N : ℤ), -1])) (hmu : mu.IsGen)
    (hn : ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of V)) (z : Z) (J), Good P.U.LG.L z J →
      val mu (r ≫ eSec t.G) z J = val (GeneratorPullback.powGen P.U.LG.L _ _ P.U.LG.rig (N - 1)) r z J)
    (pt : QkPt P.D.toPre F (k * N)) (b : TFK (R := V) F ⟶ P.A.A) (hb : P.ToA F (k * N) pt b)
    (w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F pt.g.b) (DegPre.lineε (k * N)))) (hw : w.IsGen)
    (s : Fam P.D.toPre F k) (s' t' : Fam P.D.toPre F (k * N))
    (hP : letI := H.starRing; PullAl P.D F P.oD a k N s s') (hΦ : PhiRel P.D.toPre F (k * N) pt w s' t')
    {l : ℕ} (c : Fin l → F) (σ : Fin l → H0 P.U.LG.L (k * N)) (f : Fin l → ∀ α, P.D.toPre.SecB (k * N) α)
    (hσ : ∀ i e, P.U.ExpandsAt e (k * N) (σ i) (f i))
    (hlin : ∀ α, GeneratorPullback.SecLin P.D.toPre.P.L (DegPre.famφ P.D.toPre F α) (DegPre.famε (k * N)) (t'.s α)
      (P.D.toPre.famφB α) (DegPre.famε (k * N)) (fun i => f i α) (DegPre.prB P.D.toPre F).left
      (fun i => scal (fst (TF (R := V) F) P.D.toPre.P.A).left (c i)))
    (z₀ : TFK (R := V) F ⟶ P.A.A) (ε : Fˣ) (hz₀ : letI := H.starRing; z₀ ≫ P.oA.act a = 1)
    (hW : WeilIs P.A.A P.A.L ((k * N : ℕ) : ℤ) z₀ b (unitOn ε))
    (T : Over (Spec (CommRingCat.of V))) (e : T.left ⟶ Spec (CommRingCat.of F)) (r g : T ⟶ t.G)
    (hg : g.left = e ≫ (z₀ ≫ P.U.gen.inv).left ≫ pullback.fst t.G.hom (jK V)) (z : T.left) (J)
    (hJ : Good P.U.LG.L z J) :
    (∑ i, constVal e z (c i) * sval (σ i) (r * g).left z J) * (val mu r.left z J).val ^ k =
      constVal e z (ε : F) *
        ((∑ i, constVal e z (c i) * sval (σ i) r.left z J) * (val mu (r * g).left z J).val ^ k) := by sorry
