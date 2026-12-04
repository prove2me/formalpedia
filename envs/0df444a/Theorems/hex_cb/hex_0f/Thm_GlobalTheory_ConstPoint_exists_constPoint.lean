-- Prove2me | Theorems.hex_cb.hex_0f.Thm_GlobalTheory_ConstPoint_exists_constPoint
-- name    : GlobalTheory.ConstPoint.exists_constPoint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:45:08.736506+00:00
-- url     : https://prove2.me/theorems/cb0fe2f2-7901-52fa-80fa-fa11922a887b
-- title:
--   Const Point: exists const Point
-- statement:
--   The Const Point construction uses the exists const Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsGtPtGenRelRField.lean#L210-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsGtPtGenRelRField.lean#L210-L258

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] {Y : Model Xo c β} {b : O →+* ℂ}
  {a : ArcIn D l β ℂ b} {χ : Sp ℂ⟦X⟧ ⟶ Y.X}

theorem GlobalTheory.ConstPoint.exists_constPoint (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ)
    {n : ℕ} (u : HolUnif a.D₀.P.A a.D₀.P.L n) (g₀ : Out.GtPtF a.D₀ ℂ) (z : Fin n → ℂ)
    (hz : (show Sp ℂ ⟶ _ from g₀.b.left) = (u.ex z).left) :
    ∃ (g : Out.GtPt W.P.D.toPre (Over.mk (spMap (algebraMap ℂ⟦X⟧ ℂ⟦X⟧))))
      (x : Over.mk (spMap (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) ⟶ W.t.G) (τ : W.P.U.LG.L.ι → ℂ⟦X⟧),
      (∀ y, GenRelR (A := ℂ⟦X⟧) W.w (g.s (W.e y)) (LB.pullGen _ _ _ (g₀.s y) (spMap (PowerSeries.C (R := ℂ))))) ∧
      FormalPoint.IsPointOf W.P.U.toUnifPre g x ∧
      FormalValue.IsFormalPt W.P.U.toUnifPre
        ((Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) g x.left ∧
      ∀ (jL : W.P.U.LG.L.ι) (jM : W.P.D.toPre.P.L.ι) (j₀ : a.D₀.P.L.ι), ⊤ ≤ x.left ⁻¹ᵁ W.P.U.LG.L.U jL →
        ⊤ ≤ g.b.left ⁻¹ᵁ (LB.div (a.D₀.P.L.pull W.φ) W.P.D.toPre.P.L).U (fun _ => j₀, jM) →
        valR (A := ℂ⟦X⟧) g.b.left _ (W.w.s (fun _ => j₀, jM)).val * τ jL =
          (FormalValue.tau W.P.U.toUnifPre ((Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ ℂ⟦X⟧))
            x.left jL jM).val * PowerSeries.C (u.fr j₀ z) := by sorry
