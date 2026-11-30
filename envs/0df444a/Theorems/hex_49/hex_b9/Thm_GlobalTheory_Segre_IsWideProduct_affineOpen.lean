-- Prove2me | Theorems.hex_49.hex_b9.Thm_GlobalTheory_Segre_IsWideProduct_affineOpen
-- name    : GlobalTheory.Segre.IsWideProduct.affineOpen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:05:28.08421+00:00
-- url     : https://prove2.me/theorems/49b98cf4-d5d0-4fd7-8d0d-a224708893c3
-- title:
--   Is Wide Product: affine Open
-- statement:
--   The Is Wide Product construction uses the affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/RelAmpleExternalTensorPowerGroupPower.lean#L59-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/RelAmpleExternalTensorPowerGroupPower.lean#L59-L79

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e1.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineAndGeneratedOfWideProduct
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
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
open GlobalTheory GlobalTheory.Segre
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {B Y : Scheme.{0}} {j : ℕ} {D : Fin j → Scheme.{0}} {s : Y ⟶ B}
    {d : ∀ i, D i ⟶ B} {pr : ∀ i, Y ⟶ D i}

theorem GlobalTheory.Segre.IsWideProduct.affineOpen (h : IsWideProduct s d pr) (V : B.Opens) (W : ∀ i, (D i).Opens)
    (W' : Y.Opens) (hW : ∀ i, W i ≤ d i ⁻¹ᵁ V) (h₁ : W' ≤ s ⁻¹ᵁ V) (h₂ : ∀ i, W' ≤ pr i ⁻¹ᵁ W i)
    (h₃ : ∀ y : Y, s y ∈ V → (∀ i, pr i y ∈ W i) → y ∈ W') (hV : IsAffineOpen V)
    (hA : ∀ i, IsAffineOpen (W i)) :
    IsAffineOpen W' ∧ ∀ A : Subring Γ(Y, W'), (∀ a, (s.appLE V W' h₁).hom a ∈ A) →
      (∀ i a, ((pr i).appLE (W i) W' (h₂ i)).hom a ∈ A) → A = ⊤ := by sorry
