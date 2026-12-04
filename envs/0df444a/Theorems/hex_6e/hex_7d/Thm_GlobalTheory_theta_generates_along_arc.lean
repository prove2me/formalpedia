-- Prove2me | Theorems.hex_6e.hex_7d.Thm_GlobalTheory_theta_generates_along_arc
-- name    : GlobalTheory.theta_generates_along_arc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:43:04.051671+00:00
-- url     : https://prove2.me/theorems/6e7d41b0-5b23-545e-93cc-9aefa20f9181
-- title:
--   Global Theory: theta generates along arc
-- statement:
--   The Global Theory construction uses the theta generates along arc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L281-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L281-L314

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.ThetaUnit

theorem GlobalTheory.theta_generates_along_arc (hG : GlobalFnsSt) (hS : SecBaseChangeSt)
    {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
    {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β) {O' : Type} [CommRing O'] [IsDomain O']
    [IsLocalRing O'] [IsNoetherianRing O'] {b : O →+* O'} (a : ArcIn D l β O' b) (χ : Sp (PowerSeries O') ⟶ Y.X)
    (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := O')) PowerSeries.X χ) :
    (∀ th : W.P.D.toPre.SecB 1 0,
      (∃ x, W.P.D.toPre.P.A.hom x = closedPoint (PowerSeries O') ∧ x ∈ nonzeroLocus th) →
      ∃ (σ : H0 W.P.U.LG.L 1) (fam : ∀ α, W.P.D.toPre.SecB 1 α), fam 0 = th ∧
        (∀ n, W.P.U.toUnifPre.ExpandsAt n 1 σ fam) ∧
        (∀ α, α ≠ 0 → ∃ r ∈ Ideal.span {(PowerSeries.X : PowerSeries O')}, ∃ g : W.P.D.toPre.SecB 1 α,
          SecIsMul W.P.D.toPre.P.A.hom r (fam α) g) ∧
        (∀ (σ' : H0 W.P.U.LG.L 1) (fam' : ∀ α, W.P.D.toPre.SecB 1 α), fam' 0 = th →
          (∀ n, W.P.U.toUnifPre.ExpandsAt n 1 σ' fam') → σ' = σ) ∧
        (∀ s : H0 W.P.U.LG.L 1, ∃! r : PowerSeries O', SecIsMul W.t.G.hom r s σ) ∧
        (∀ (s : H0 W.P.U.LG.L 1) (r : PowerSeries O'), SecIsMul W.t.G.hom r s σ →
          (IsUnit r ↔ NonzeroOnSpecial W.P.U s)) ∧
        (∃ w₂, IsRigIso W.m.cm W.P.U.LG Y.t.PP w₂) ∧
        ∀ w₂ : LB.Iso W.P.U.LG.L (Y.t.PP.L.pull W.m.φ), w₂.IsGen →
          (∀ (V : Y.X.Opens) (s : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j)), ⊤ ≤ χ ⁻¹ᵁ V →
            s ∈ secOn Y.t.PP.L (Y.t.G.hom ⁻¹ᵁ V) →
            (∃! r : PowerSeries O', PullsToMul W.t.G.hom W.m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) s r σ) ∧
            ∀ r : PowerSeries O', PullsToMul W.t.G.hom W.m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) s r σ →
              (IsUnit r ↔ ∃ g j, Y.t.G.hom g = χ (closedPoint (PowerSeries O')) ∧
                g ∈ Y.t.G.left.basicOpen (s j))) ∧
          (PushInvertible Y.t.G Y.t.PP.L → (∃ V θ, ⊤ ≤ χ ⁻¹ᵁ V ∧ IsPushGen Y.t.G Y.t.PP.L V θ) ∧
            ∀ V θ, ⊤ ≤ χ ⁻¹ᵁ V → IsPushGen Y.t.G Y.t.PP.L V θ →
              ∃ r : (PowerSeries O')ˣ, PullsToMul W.t.G.hom W.m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) θ r.val σ)) ∧
    ∀ th₀ : a.D₀.P.L.Sec, (∃! th, IsPullTerm W.P.D.toPre W.φ W.w th₀ th) ∧
      ∀ th, IsPullTerm W.P.D.toPre W.φ W.w th₀ th → (∀ y, ∃ x, a.D₀.P.A.hom x = y ∧ x ∈ nonzeroLocus th₀) →
        ∀ y, ∃ x, W.P.D.toPre.P.A.hom x = y ∧ x ∈ nonzeroLocus th := by sorry
