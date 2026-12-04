-- Prove2me | Theorems.hex_b0.hex_d6.Thm_GlobalTheory_BoxTheta_box_act
-- name    : GlobalTheory.BoxTheta.box_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:43:44.21619+00:00
-- url     : https://prove2.me/theorems/b0d614e8-f367-5e31-bd22-4c34dd878498
-- title:
--   Box Theta: box act
-- statement:
--   The Box Theta construction uses the box act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsGenOfSection.lean#L142-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsGenOfSection.lean#L142-L198

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxTheta
variable {S : Scheme.{0}}

theorem GlobalTheory.BoxTheta.box_act (hG : GlobalFnsSt) {j : ℕ} {A A' : PolAV S} (pA : IsPowPolAV A' A j) {T : Over S} (k : ℕ)
    (θ' : ThetaGrp A'.A A'.L (k : ℤ) T) (θ : Fin j → ThetaGrp A.A A.L (k : ℤ) T)
    (hθ : ∀ i, (θ i).pt = θ'.pt ≫ pA.pr i) :
    ∃ c : Γ(T.left, ⊤), IsUnit ((fst T A'.A).left.appTop.hom c) ∧
      ∀ (t u : Fin j → LB.Sec (LB.LinComb A.L (K := Fin 1) (fun _ => (snd T A.A).left) (fun _ => (k : ℤ))))
        (t' u' t'' : LB.Sec (LB.LinComb A'.L (K := Fin 1) (fun _ => (snd T A'.A).left) (fun _ => (k : ℤ)))),
        (∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A'.A).left) (z : Z) (J J'), Good A.L z J → Good A'.L z J' →
          (bw pA.w (r ≫ (snd T A'.A).left) z (fun i => J ((r ≫ (snd T A'.A).left) ≫ (pA.pr i).left))
            (J' (r ≫ (snd T A'.A).left)) ^ k).val * sval t' r z J' = ∏ i, sval (t i) (r ≫ (T ◁ pA.pr i).left) z J) →
        (∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A'.A).left) (z : Z) (J J'), Good A.L z J → Good A'.L z J' →
          (bw pA.w (r ≫ (snd T A'.A).left) z (fun i => J ((r ≫ (snd T A'.A).left) ≫ (pA.pr i).left))
            (J' (r ≫ (snd T A'.A).left)) ^ k).val * sval u' r z J' = ∏ i, sval (u i) (r ≫ (T ◁ pA.pr i).left) z J) →
        (∀ i, IsActOf A.A A.L (k : ℤ) (θ i) (t i) (u i)) → IsActOf A'.A A'.L (k : ℤ) θ' t' t'' →
        ∀ jj, t''.f jj = liftFun A'.A _ c * u'.f jj := by sorry
