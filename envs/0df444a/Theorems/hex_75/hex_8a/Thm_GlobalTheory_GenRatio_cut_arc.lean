-- Prove2me | Theorems.hex_75.hex_8a.Thm_GlobalTheory_GenRatio_cut_arc
-- name    : GlobalTheory.GenRatio.cut_arc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:53.718413+00:00
-- url     : https://prove2.me/theorems/758adbc9-be87-533b-a567-783006deaa23
-- title:
--   Gen Ratio: cut arc
-- statement:
--   The Gen Ratio construction uses the cut arc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HasSumThetaGeneratorChartRatio.lean#L217-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HasSumThetaGeneratorChartRatio.lean#L217-L283

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumThetaGeneratorChartRatio
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.GenRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
open scoped LaurentSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable (Y : Model Xo c β) (V : Y.X.Opens) (s₀ : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j))
  (w₀ : LB.Iso Y.oF.t.PP.L (Xo.univ.t.PP.L.pull Y.m0.toSABMap.φ)) (w₁ : LB.Iso Y.oF.t.PP.L (Y.t.PP.L.pull Y.m.φ))
variable {Y V s₀ w₀ w₁}

theorem GlobalTheory.GenRatio.cut_arc (hG : Out.GlobalFnsSt) (h₀ : RigIso Y.m0.toSABMap w₀) (h₁ : RigIso Y.m w₁)
    {A S : Type} [CommRing A] [CommRing S] (io : A →+* S) {χ : Sp A ⟶ Y.X} {t : SAB H (Sp A)} (m : SABMap t Y.t χ)
    (θ : LB.Sec t.PP.L) (r : A) (w : LB.Iso t.PP.L (Y.t.PP.L.pull m.φ)) (hw : RigIso m w)
    (hθ : ∀ (Z : Scheme.{0}) (q : Z ⟶ t.G.left) (p : Z) j k,
      m.φ (q p) ∈ Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j → q p ∈ t.PP.L.U k →
      gs (q ≫ m.φ) p _ (s₀ j) = (gw w q p j k).val * (Geo.Tor.cst (q ≫ t.G.hom) p r * gs q p _ (θ.f k)))
    {z : Sp S ⟶ Xo.XF c} {x : Sp S ⟶ Xo.X} (s : LB.Sec (PPx x)) {t' : SAB H (Sp S)} (m1 : SABMap t' Xo.univ.t x)
    (m2 : SABMap t' t (spMap io)) (φ : t'.G.left ⟶ Y.oF.t.G.left) (zj : z ≫ Y.j = spMap io ≫ χ)
    (zx : z ≫ pullback.fst _ _ = x) (φb : φ ≫ Y.oF.t.G.hom = t'.G.hom ≫ z) (φ1 : φ ≫ Y.m0.toSABMap.φ = m1.φ)
    (φ2 : φ ≫ Y.m.φ = m2.φ ≫ m.φ) (w1 : LB.Iso t'.PP.L (Xo.univ.t.PP.L.pull m1.φ))
    (w2 : LB.Iso t'.PP.L (t.PP.L.pull m2.φ)) (σ' : LB.Sec t'.PP.L) (s1 : LB.Sec (Xo.univ.t.PP.L.pull m1.φ))
    (θ2 : LB.Sec (t.PP.L.pull m2.φ)) (r1 : RigIso m1 w1) (r2 : RigIso m2 w2) (i1 : IsoMaps w1 σ' s1)
    (i2 : IsoMaps w2 σ' θ2) (ps : PullSec m2.φ θ θ2)
    (hc : ∀ g : t'.G.left ⟶ Gx x, g ≫ (snd (Over.mk x) Xo.univ.t.G).left = m1.φ →
        g ≫ (fst (Over.mk x) Xo.univ.t.G).left = t'.G.hom →
        ∀ j (h : (Xo.univ.t.PP.L.pull m1.φ).U j ≤ g ⁻¹ᵁ (PPx x).U (fun _ => j PUnit.unit)),
          s1.f j = (g.appLE _ _ h).hom (s.f (fun _ => j PUnit.unit))) :
    Cut Y V s₀ w₀ w₁ z x (io r) s := by sorry
