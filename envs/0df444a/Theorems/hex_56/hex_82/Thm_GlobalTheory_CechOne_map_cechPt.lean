-- Prove2me | Theorems.hex_56.hex_82.Thm_GlobalTheory_CechOne_map_cechPt
-- name    : GlobalTheory.CechOne.map_cechPt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T14:54:52.310829+00:00
-- url     : https://prove2.me/theorems/56820701-4e55-5b73-92d2-db5cdafd8a77
-- title:
--   Cech One: map cech Pt
-- statement:
--   The Cech One construction uses the map cech Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L89-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L89-L99

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CechOne
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.CechOne.map_cechPt {Y X Y' X' : Scheme.{0}} (f : Y ⟶ X) (f' : Y' ⟶ X') (k k' : ℕ) {Z : Scheme.{0}} (x : Z ⟶ X)
    (y : Fin (k + 1) → (Z ⟶ Y)) (h : ∀ i, y i ≫ f = x) (x' : Z ⟶ X') (y' : Fin (k' + 1) → (Z ⟶ Y')) (h' : ∀ i, y' i ≫ f' = x')
    (M : (cech f).obj (op ⦋k⦌) ⟶ (cech f').obj (op ⦋k'⦌))
    (hM : WidePullback.lift (arrows := fun _ : Fin (k + 1) => yoneda.map f) (yoneda.map x) (fun i => yoneda.map (y i))
        (fun i => by rw [← yoneda.map_comp, h i]) ≫ M =
      WidePullback.lift (arrows := fun _ : Fin (k' + 1) => yoneda.map f') (yoneda.map x') (fun i => yoneda.map (y' i))
        (fun i => by rw [← yoneda.map_comp, h' i])) :
    M.app (op Z) (cechPt f k x y h) = cechPt f' k' x' y' h' := by sorry
