-- Prove2me | Theorems.hex_a1.hex_6e.Thm_GlobalTheory_ZJ_section_eq_of_coord
-- name    : GlobalTheory.ZJ.section_eq_of_coord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:35:35.229899+00:00
-- url     : https://prove2.me/theorems/a16e2a8a-81bd-5f4d-b673-918d6d7085c7
-- title:
--   ZJ: section eq of coord
-- statement:
--   The ZJ construction uses the section eq of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L195-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L195-L338

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_85.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgHomEqOfReductionEqOfCoordsEq
import Definitions.hex_e2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointEqOfReductionCoords
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ

theorem GlobalTheory.ZJ.section_eq_of_coord {G Z X : Scheme.{0}} (q : G ⟶ Z) (W : G.Opens) (w : G) (hw : w ∈ W) {g : ℕ}
    (u : Fin g → Γ(G, W))
    (hc : IsLocalRing.maximalIdeal (G.presheaf.stalk w) =
      Ideal.span (Set.range fun i => (G.presheaf.germ W w hw).hom (u i)) ⊔
      ((IsLocalRing.maximalIdeal (Z.presheaf.stalk (q w))).map (q.stalkMap w).hom).radical)
    {O : Type} [CommRing O] [IsLocalRing O]
    (hk : ∀ x : IsLocalRing.ResidueField O, x ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ x ^ n = 1)
    (x : X ⟶ Sp O) [Smooth x] (F : X ⟶ G) (y : Sp O ⟶ Z) (hF : F ≫ q = x ≫ y)
    (hmono : ∀ (T : Scheme.{0}) (α β : T ⟶ X) (r : T ⟶ Sp (IsLocalRing.ResidueField O)),
      α ≫ x = r ≫ spMap (IsLocalRing.residue O) → β ≫ x = r ≫ spMap (IsLocalRing.residue O) →
      α ≫ F = β ≫ F → α = β)
    (c c' : Sp O ⟶ X) (hcx : c ≫ x = 𝟙 _) (hcx' : c' ≫ x = 𝟙 _) (a a' : Sp O ⟶ W.toScheme)
    (ha : c ≫ F = a ≫ W.ι) (ha' : c' ≫ F = a' ≫ W.ι)
    (hw' : (a ≫ W.ι) (IsLocalRing.closedPoint O) = w)
    (hr : spMap (IsLocalRing.residue O) ≫ a = spMap (IsLocalRing.residue O) ≫ a')
    (hu : ∀ i, (ptVal W a).hom (u i) = (ptVal W a').hom (u i)) : c = c' := by sorry
