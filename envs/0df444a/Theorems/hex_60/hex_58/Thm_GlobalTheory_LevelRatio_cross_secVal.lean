-- Prove2me | Theorems.hex_60.hex_58.Thm_GlobalTheory_LevelRatio_cross_secVal
-- name    : GlobalTheory.LevelRatio.cross_secVal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:38.262608+00:00
-- url     : https://prove2.me/theorems/6058ab74-d756-5ff8-9cdf-40ef3fbba0f8
-- title:
--   Level Ratio: cross sec Val
-- statement:
--   The Level Ratio construction uses the cross sec Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPtsEquiv.lean#L115-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPtsEquiv.lean#L115-L159

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_9e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPtsEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LevelRatio
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : Unif I D A G) (F : Type) [Field F] [Algebra (FractionRing R) F] {k : ℕ}

theorem GlobalTheory.LevelRatio.cross_secVal (hG : GlobalFnsSt) (hK : KerPowSt) (hk : 1 ≤ k) (p : QkPt D.toPre F k)
    (x : TFK (R := R) F ⟶ A.A) (xG : TF (R := R) F ⟶ G) (hx : QkToAkU U.toUnifPre F k p x)
    (hxG : x.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R) = xG.left) : xG ^ k = 1 ∧
    ∀ (v : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))), v.IsGen →
      ∀ (σ₁ σ₂ σ₁' σ₂' : H0 U.LG.L k) (f₁ f₂ f₁' f₂' : ∀ x, SecBMod D.toPre k x) (s₁ s₂ s₁' s₂' : Fam D.toPre F k)
        (e₁ e₂ e₁' e₂' : F), (∀ n, U.toUnifPre.ExpandsAt n k σ₁ f₁) → (∀ n, U.toUnifPre.ExpandsAt n k σ₂ f₂) →
        (∀ n, U.toUnifPre.ExpandsAt n k σ₁' f₁') → (∀ n, U.toUnifPre.ExpandsAt n k σ₂' f₂') →
        (∀ x, famComp D.toPre F k x s₁ = e₁ • resF D.toPre F k x (f₁ x)) →
        (∀ x, famComp D.toPre F k x s₂ = e₂ • resF D.toPre F k x (f₂ x)) →
        (∀ x, famComp D.toPre F k x s₁' = e₁' • resF D.toPre F k x (f₁' x)) →
        (∀ x, famComp D.toPre F k x s₂' = e₂' • resF D.toPre F k x (f₂' x)) →
        PhiRel D.toPre F k p v s₁ s₁' → PhiRel D.toPre F k p v s₂ s₂' →
        ∀ (z : TF (R := R) F ⟶ G) (j j' : U.LG.L.ι), ⊤ ≤ (z * xG).left ⁻¹ᵁ U.LG.L.U j → ⊤ ≤ z.left ⁻¹ᵁ U.LG.L.U j' →
          e₁ * FormalValue.secVal (S := F) U.toUnifPre σ₁ (z * xG).left j *
              (e₂' * FormalValue.secVal (S := F) U.toUnifPre σ₂' z.left j') =
            e₂ * FormalValue.secVal (S := F) U.toUnifPre σ₂ (z * xG).left j *
              (e₁' * FormalValue.secVal (S := F) U.toUnifPre σ₁' z.left j') := by sorry
