-- Prove2me | Theorems.hex_6f.hex_b1.Thm_GlobalTheory_theta_operators_at_points
-- name    : GlobalTheory.theta_operators_at_points
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:49:32.760484+00:00
-- url     : https://prove2.me/theorems/6fb1317f-1301-5171-b408-5f91cc35b8f7
-- title:
--   Global Theory: theta operators at points
-- statement:
--   The Global Theory construction uses the theta operators at points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ToFSurjectiveFractionRing.lean#L604-L660
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ToFSurjectiveFractionRing.lean#L604-L660

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar GlobalTheory.ThetaTranslate

theorem GlobalTheory.theta_operators_at_points (hG : GlobalFnsSt) (hK : KerPowSt) :
    (∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegData R I)
      (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R)))
      [GrpObj G] [IsCommMonObj G] (U : Unif I D A G) (F : Type) [Field F] [Algebra (FractionRing R) F] (k : ℕ),
      1 ≤ k → ∀ (p : QkPt D.toPre F k) (x : TFK (R := R) F ⟶ A.A), QkToAkU U.toUnifPre F k p x →
      ∀ (w : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK R)))), w.IsGen →
      (∃ v : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k)), v.IsGen) ∧
      ∀ (v : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))), v.IsGen →
      (∀ t, ∃ s s' t', U.toUnifPre.ExpandsF F k w t s ∧ PhiRel D.toPre F k p v s s' ∧
        U.toUnifPre.ExpandsF F k w t' s') ∧
      (∃ θ : ThetaGrp A.A A.L (k : ℤ) (TFK (R := R) F), θ.pt = x ∧ ∀ t t' s s', U.toUnifPre.ExpandsF F k w t s →
        U.toUnifPre.ExpandsF F k w t' s' → (PhiRel D.toPre F k p v s s' ↔ IsActOf A.A A.L (k : ℤ) θ t t')) ∧
      ∀ (t₁ t₂ t₁' t₂' : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := R) F))) (s₁ s₂ s₁' s₂' : Fam D.toPre F k),
        U.toUnifPre.ExpandsF F k w t₁ s₁ → U.toUnifPre.ExpandsF F k w t₂ s₂ →
        PhiRel D.toPre F k p v s₁ s₁' → PhiRel D.toPre F k p v s₂ s₂' →
        U.toUnifPre.ExpandsF F k w t₁' s₁' → U.toUnifPre.ExpandsF F k w t₂' s₂' →
        ∀ (z : TFK (R := R) F ⟶ A.A) (a b : Fin 1 → A.L.ι),
          ⊤ ≤ (ptSecT A.A (z * x)).left ⁻¹ᵁ (LPow A.A A.L (k : ℤ) (TFK (R := R) F)).U a →
          ⊤ ≤ (ptSecT A.A z).left ⁻¹ᵁ (LPow A.A A.L (k : ℤ) (TFK (R := R) F)).U b →
          valF (F := F) (ptSecT A.A (z * x)).left _ (t₁.f a) * valF (F := F) (ptSecT A.A z).left _ (t₂'.f b) =
            valF (F := F) (ptSecT A.A (z * x)).left _ (t₂.f a) * valF (F := F) (ptSecT A.A z).left _ (t₁'.f b)) ∧
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (c : Coeff l)
      (O : Type) [CommRing O] (β : O →+* c.F) (k : Type) [Field k] (b : O →+* k) (a : ArcIn D l β k b)
      (P : DegData (PowerSeries k) (Ideal.span {PowerSeries.X})) [Module (𝓞 E) P.toPre.X]
      (oP : letI := H.starRing; P.toPre.OAct (𝓞 E)) (φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left)
      (he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A)
      (w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)) (e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X) (hW : WitData a P oP φ he w e)
      (F : Type) [Field F] [Algebra (FractionRing (PowerSeries k)) F] [Algebra (FractionRing k) F]
      (k₀ : Type) [Field k₀] [Algebra (FractionRing k) k₀], Function.Surjective (toF (R := k) k₀) →
      ∀ (f : k₀ →+* F) (j : ℕ) (hj : 1 ≤ j) (q₀ : QkPt a.D₀ k₀ j), (∀ z, (j : ℤ) ∣ a.be q₀.y z) →
      (∃ v₀ : LB.Gen (LB.LinComb a.D₀.P.L (DegPre.lineφ a.D₀ k₀ q₀.g.b) (DegPre.lineε j)), v₀.IsGen) ∧
      (∀ v₀ : LB.Gen (LB.LinComb a.D₀.P.L (DegPre.lineφ a.D₀ k₀ q₀.g.b) (DegPre.lineε j)), v₀.IsGen →
        ∀ α s₀, ∃! s₀', IsPhiTranslate a.D₀ k₀ j q₀ v₀ α s₀ s₀') ∧
      ∀ q : QkPt a.D₀ F j, QkExt f q₀ q →
        (IsAlgClosed F → (∀ x, algebraMap (FractionRing k) F (algebraMap k _ x) = constF k F x) →
          ∃ p : QkPt P.toPre F j, p.y = e q.y ∧ ∀ z, GenRel w (p.g.s (e z)) (q.g.s z)
            (toF (R := PowerSeries k) F PowerSeries.X ^ (a.be q.y z / j))) ∧
        ∀ p : QkPt P.toPre F j, p.y = e q.y →
          (∀ z, GenRel w (p.g.s (e z)) (q.g.s z) (toF (R := PowerSeries k) F PowerSeries.X ^ (a.be q.y z / j))) →
          ∀ (v₀ : LB.Gen (LB.LinComb a.D₀.P.L (DegPre.lineφ a.D₀ k₀ q₀.g.b) (DegPre.lineε j)))
            (v : LB.Gen (LB.LinComb P.toPre.P.L (DegPre.lineφ P.toPre F p.g.b) (DegPre.lineε j))),
            v₀.IsGen → v.IsGen → ∃ κ : F, κ ≠ 0 ∧ GenRel (F := F) w v (LB.pullGen _ _ _ v₀ (spMap f)) κ ∧
              ∀ (α : a.D₀.X) (n : ℤ), j * n = a.be q₀.y α →
                ∀ (s₀ : SecBMod a.D₀ j α) (s₀' : SecBMod a.D₀ j (α + q₀.y)),
                  IsPhiTranslate a.D₀ k₀ j q₀ v₀ α s₀ s₀' →
                  PhiRel P.toPre F j p v (constFam hW F hG hj α s₀)
                    ((κ * toF (R := PowerSeries k) F PowerSeries.X ^ n) • constFam hW F hG hj (α + q₀.y) s₀') := by sorry
