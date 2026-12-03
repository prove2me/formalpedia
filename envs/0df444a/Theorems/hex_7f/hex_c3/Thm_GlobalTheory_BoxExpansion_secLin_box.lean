-- Prove2me | Theorems.hex_7f.hex_c3.Thm_GlobalTheory_BoxExpansion_secLin_box
-- name    : GlobalTheory.BoxExpansion.secLin_box
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:06:55.278168+00:00
-- url     : https://prove2.me/theorems/7fc3a9d3-8697-5ebf-93b1-8333e07c646f
-- title:
--   Box Expansion: sec Lin box
-- statement:
--   The Box Expansion construction uses the sec Lin box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ProdSumReindex.lean#L292-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ProdSumReindex.lean#L292-L322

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
variable {F : Type} [CommRing F] {j : ℕ} {n : Fin j → ℕ} {N : ℕ} (e : Fin N ≃ ∀ i, Fin (n i)) (C : F)
  (c : ∀ i, Fin (n i) → F)

theorem GlobalTheory.BoxExpansion.secLin_box {X X' Y Y' B B' : Scheme.{0}} {M : LB X} {M' : LB X'} (hM : M.IsLB) (hM' : M'.IsLB)
    {pr : Fin j → (X' ⟶ X)} (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) {K : Type} [Fintype K] {ε : K → ℤ}
    {φ' : K → (Y' ⟶ X')} {φ : Fin j → K → (Y ⟶ X)} {ψ' : K → (B' ⟶ X')} {ψ : Fin j → K → (B ⟶ X)}
    {p : Fin j → (Y' ⟶ Y)} {q : Fin j → (B' ⟶ B)} {h' : Y' ⟶ B'} {h : Y ⟶ B}
    {π' : Y' ⟶ Spec (CommRingCat.of F)} {π : Y ⟶ Spec (CommRingCat.of F)}
    (e₁ : ∀ a, φ' a = h' ≫ ψ' a) (e₂ : ∀ i, h' ≫ q i = p i ≫ h) (e₃ : ∀ i, p i ≫ π = π')
    (S S₁ : LB.Sec (LB.LinComb M' φ' ε)) (s : ∀ i, LB.Sec (LB.LinComb M (φ i) ε))
    (f : ∀ i, Fin (n i) → LB.Sec (LB.LinComb M (ψ i) ε)) (f' : Fin N → LB.Sec (LB.LinComb M' ψ' ε))
    (hS₁ : ∀ jj, S₁.f jj = resTop _ (scal π' C) * S.f jj)
    (hS : ∀ y J J', Good M y J → Good M' y J' →
      (∏ a, bw w (𝟙 Y' ≫ φ' a) y (fun i => J ((𝟙 Y' ≫ φ' a) ≫ pr i)) (J' (𝟙 Y' ≫ φ' a)) ^ ε a).val *
        sval S (𝟙 Y') y J' = ∏ i, sval (s i) (𝟙 Y' ≫ p i) y J)
    (hf : ∀ l y J J', Good M y J → Good M' y J' →
      (∏ a, bw w (h' ≫ ψ' a) y (fun i => J ((h' ≫ ψ' a) ≫ pr i)) (J' (h' ≫ ψ' a)) ^ ε a).val *
        sval (f' l) h' y J' = ∏ i, sval (f i (e l i)) (h' ≫ q i) y J)
    (hs : ∀ i, GeneratorPullback.SecLin M (φ i) ε (s i) (ψ i) ε (f i) h (fun a => scal π (c i a))) :
    GeneratorPullback.SecLin M' φ' ε S₁ ψ' ε f' h' (fun l => scal π' (C * ∏ i, c i (e l i))) := by sorry
