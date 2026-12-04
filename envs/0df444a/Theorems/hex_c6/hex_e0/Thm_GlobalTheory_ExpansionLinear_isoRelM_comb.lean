-- Prove2me | Theorems.hex_c6.hex_e0.Thm_GlobalTheory_ExpansionLinear_isoRelM_comb
-- name    : GlobalTheory.ExpansionLinear.isoRelM_comb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:45:07.760168+00:00
-- url     : https://prove2.me/theorems/c6e0a473-2fe6-5f01-a7df-59bd517dcc84
-- title:
--   Expansion Linear: iso Rel M comb
-- statement:
--   The Expansion Linear construction uses the iso Rel M comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExpandsFSum.lean#L76-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExpandsFSum.lean#L76-L93

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsFSum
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
open GlobalTheory GlobalTheory.ExpansionLinear
variable {X Y Y' : Scheme.{0}}

theorem GlobalTheory.ExpansionLinear.isoRelM_comb {X₁ X₂ Z₁ Z₂ : Scheme.{0}} (L₁ : LB X₁) (L₂ : LB X₂)
    (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂) (w : LB.Iso (L₁.pull f₁) (L₂.pull f₂)) (m : Y' ⟶ Y)
    (k : ℕ) (g₁ : Z₁ ⟶ X₁) (h₁ : Y' ⟶ Z₁) (g₂ : Z₂ ⟶ X₂) (h₂ : Y' ⟶ Z₂)
    (e₁ : h₁ ≫ g₁ = m ≫ f₁) (e₂ : h₂ ≫ g₂ = m ≫ f₂) {I : Type} [Fintype I]
    (a : I → LB.Sec (LB.LinComb L₁ (K := Fin 1) (fun _ => g₁) (fun _ => (k : ℤ))))
    (b : I → LB.Sec (LB.LinComb L₂ (K := Fin 1) (fun _ => g₂) (fun _ => (k : ℤ))))
    (α : I → Γ(Z₁, ⊤)) (β : I → Γ(Z₂, ⊤)) (hαβ : ∀ l, h₁.appTop.hom (α l) = h₂.appTop.hom (β l))
    (a₀ : LB.Sec (LB.LinComb L₁ (K := Fin 1) (fun _ => g₁) (fun _ => (k : ℤ))))
    (b₀ : LB.Sec (LB.LinComb L₂ (K := Fin 1) (fun _ => g₂) (fun _ => (k : ℤ))))
    (ha : ∀ j, a₀.f j = ∑ l, resTop _ (α l) * (a l).f j)
    (hb : ∀ j, b₀.f j = ∑ l, resTop _ (β l) * (b l).f j)
    (H : ∀ l, GeneratorPullback.IsoRelM L₁ L₂ f₁ f₂ w m k g₁ h₁ (a l) g₂ h₂ (b l)) :
    GeneratorPullback.IsoRelM L₁ L₂ f₁ f₂ w m k g₁ h₁ a₀ g₂ h₂ b₀ := by sorry
