-- Prove2me | Theorems.hex_b7.hex_84.Thm_GlobalTheory_BoxExpansion_isoRel_germ
-- name    : GlobalTheory.BoxExpansion.isoRel_germ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:06:55.872148+00:00
-- url     : https://prove2.me/theorems/b784d680-803c-5cd5-a6e3-99cf57c94446
-- title:
--   Box Expansion: iso Rel germ
-- statement:
--   The Box Expansion construction uses the iso Rel germ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ProdSumReindex.lean#L64-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ProdSumReindex.lean#L64-L82

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxExpansion
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
variable {X X₁ X₂ Y Y' Z Z₁ Z₂ : Scheme.{0}}
variable {L₁ : LB X₁} {L₂ : LB X₂} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {w : LB.Iso (L₁.pull f₁) (L₂.pull f₂)}
  {m : Y' ⟶ Y} {k : ℕ} {g₁ : Z₁ ⟶ X₁} {h₁ : Y' ⟶ Z₁}
  {a : LB.Sec (LB.LinComb L₁ (K := Fin 1) (fun _ => g₁) (fun _ => (k : ℤ)))} {g₂ : Z₂ ⟶ X₂} {h₂ : Y' ⟶ Z₂}
  {b : LB.Sec (LB.LinComb L₂ (K := Fin 1) (fun _ => g₂) (fun _ => (k : ℤ)))}

theorem GlobalTheory.BoxExpansion.isoRel_germ (r : Z ⟶ Y') (z : Z) (j₁ : L₁.ι) (j₂ : L₂.ι)
    (hz : r z ∈ GeneratorPullback.isoW L₁ L₂ f₁ f₂ m g₁ h₁ g₂ h₂ (fun _ => j₂, fun _ => j₁) (fun _ => j₁) (fun _ => j₂)) :
    gs r z _ ((Y'.presheaf.map (homOfLE (inf_le_right :
        GeneratorPullback.isoW L₁ L₂ f₁ f₂ m g₁ h₁ g₂ h₂ (fun _ => j₂, fun _ => j₁) (fun _ => j₁) (fun _ => j₂) ≤
          h₂ ⁻¹ᵁ LB.wchart L₂ (fun _ : Fin 1 => g₂) (fun _ => j₂))).op).hom ((h₂.app _).hom (b.f (fun _ => j₂)))) =
      gs (r ≫ h₂) z (LB.wchart L₂ (fun _ : Fin 1 => g₂) (fun _ => j₂)) (b.f (fun _ => j₂)) ∧
    gs r z _ ((res (inf_le_left.trans inf_le_left :
          GeneratorPullback.isoW L₁ L₂ f₁ f₂ m g₁ h₁ g₂ h₂ (fun _ => j₂, fun _ => j₁) (fun _ => j₁) (fun _ => j₂) ≤
            m ⁻¹ᵁ (LB.div (L₂.pull f₂) (L₁.pull f₁)).U (fun _ => j₂, fun _ => j₁))
          (pullU m _ (w.s (fun _ => j₂, fun _ => j₁)))).val ^ k *
      (Y'.presheaf.map (homOfLE (inf_le_left.trans inf_le_right :
        GeneratorPullback.isoW L₁ L₂ f₁ f₂ m g₁ h₁ g₂ h₂ (fun _ => j₂, fun _ => j₁) (fun _ => j₁) (fun _ => j₂) ≤
          h₁ ⁻¹ᵁ LB.wchart L₁ (fun _ : Fin 1 => g₁) (fun _ => j₁))).op).hom ((h₁.app _).hom (a.f (fun _ => j₁)))) =
      (pw w (r ≫ m) z j₁ j₂ ^ k).val *
        gs (r ≫ h₁) z (LB.wchart L₁ (fun _ : Fin 1 => g₁) (fun _ => j₁)) (a.f (fun _ => j₁)) := by sorry
