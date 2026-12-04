-- Prove2me | Theorems.hex_d9.hex_1d.Thm_GlobalTheory_ArcSpecialise_level_specialises
-- name    : GlobalTheory.ArcSpecialise.level_specialises
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:46.433074+00:00
-- url     : https://prove2.me/theorems/d91dc00c-357e-504d-bbeb-7a5024a6e5c3
-- title:
--   Arc Specialise: level specialises
-- statement:
--   The Arc Specialise construction uses the level specialises property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ArcDataSpecialiseAtUniformiser.lean#L52-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ArcDataSpecialiseAtUniformiser.lean#L52-L195

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Definitions.hex_f6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothOfRelativeDimensionOfGeneric
import Definitions.hex_16.hex_66.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DvrAdmissibleBaseAndPowerSeriesEvalUniformiser
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitPsiOnBasicOpen
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUSpecialises
import Definitions.hex_c6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcDataSpecialiseAtUniformiser
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open NumberField ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om)
open GlobalTheory.ArcTransport (unitStk GtRel)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'} {a : ArcIn D l β O' b} {R R' : Type} [CommRing R]
  [IsDomain R] [CommRing R'] [IsDomain R'] {I : Ideal R} {I' : Ideal R'} {f : O' →+* R} {u : R} {χ : Sp R ⟶ Y.X}
set_option maxHeartbeats 1600000

theorem GlobalTheory.ArcSpecialise.level_specialises (hL : Laws) (hL₂ : Laws2) (hT : TwistBaseChangeStatement) (hR : AdmBase R I)
    (hR' : AdmBase R' I') (W : ArcWit Y a I f u χ) (hχ : χ ≫ Y.s = spMap f ≫ spMap b) {g : R →+* R'}
    {G' : Over (Sp R')} [GrpObj G'] [IsCommMonObj G'] {bc : G' ≅ (Over.pullback (specOf g)).obj W.t.G}
    (mbc : IsMonHom bc.hom) {A' : PolAV (Sp (FractionRing R'))} {D' : DegData R' I'}
    {hD : IsPullDeg g W.P.D.toPre D'.toPre} {U' : Unif I' D' A' G'} (hPU : IsPullUnif g hD bc W.P.U U')
    {w' : LB.Iso D'.toPre.P.L (a.D₀.P.L.pull (PsiEvenPull.proj hD ≫ W.φ))} (T : Tri W.w hD.w w')
    {F' : Type} [Field F'] [Algebra (FractionRing R') F'] [Algebra (FractionRing O') F'] (σ : R →+* PowerSeries F')
    (hσ : Function.Injective σ)
    (h₁ : ∀ x, σ (f x) = PowerSeries.C (algebraMap (FractionRing O') F' (algebraMap O' _ x)))
    (h₂ : ∀ r, PowerSeries.constantCoeff (σ r) = algebraMap (FractionRing R') F' (algebraMap R' _ (g r)))
    {uF : F'} (huF : uF = algebraMap (FractionRing R') F' (algebraMap R' _ (g u))) (h0 : uF ≠ 0)
    (yF : Sp F' ⟶ Xo.XF c) (hyF : yF ≫ Y.j = jFK (R := R') F' ≫ jK R' ≫ spMap g ≫ χ)
    (k : ℕ) (p₀ : QkPt a.D₀ (FractionRing O') k) (s : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G)
    (hs : (k = l.A ∧ ∃ v, HEq p₀ (a.etaA v) ∧ s = Y.oF.etaA v) ∨
      (k = l.M ∧ ∃ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
        HEq p₀ (a.eta v) ∧ s = Y.oF.eta v))
    (q₀ : QkPt a.D₀ F' k) (q : QkPt D'.toPre F' k) (x : TFK (R := R') F' ⟶ A'.A)
    (e₁ : QkExt (algebraMap _ F') p₀ q₀) (e₂ : hD.xe q.y = W.e q₀.y)
    (e₃ : ∀ z z', hD.xe z' = W.e z → GenRel w' (q.g.s z') (q₀.g.s z) (uF ^ (a.be q₀.y z / k)))
    (e₄ : x.left ≫ U'.gen.inv.left ≫ pullback.fst G'.hom (jK R') ≫ bc.hom.left ≫
      pullback.fst W.t.G.hom (specOf g) ≫ W.m.φ = yF ≫ s.left ≫ Y.m.φ) :
    QkToAkU U'.toUnifPre F' k q x := by sorry
