-- Prove2me | Theorems.hex_53.hex_2e.Thm_GlobalTheory_ZJ_const_mod_coord
-- name    : GlobalTheory.ZJ.const_mod_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:43:26.332543+00:00
-- url     : https://prove2.me/theorems/532e52dd-e0b5-5310-8d9e-b4f645ebafed
-- title:
--   ZJ: const mod coord
-- statement:
--   The ZJ construction uses the const mod coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L142-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L142-L187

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

theorem GlobalTheory.ZJ.const_mod_coord {G Z : Scheme.{0}} (q : G ⟶ Z) (W : G.Opens) (w : G) (hw : w ∈ W) {g : ℕ}
    (u : Fin g → Γ(G, W))
    (hc : IsLocalRing.maximalIdeal (G.presheaf.stalk w) =
      Ideal.span (Set.range fun i => (G.presheaf.germ W w hw).hom (u i)) ⊔
      ((IsLocalRing.maximalIdeal (Z.presheaf.stalk (q w))).map (q.stalkMap w).hom).radical)
    {L k : Type} [CommRing L] [IsLocalRing L] [_root_.IsReduced L]
    [Field k] (hk : ∀ x : k, x ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ x ^ n = 1)
    (κ : k →+* L) (ε : L →+* k) (hεκ : ∀ x, ε (κ x) = x) (hu : ∀ x, ε x ≠ 0 → IsUnit x)
    (m : Sp L ⟶ W.toScheme) (hm : (m ≫ W.ι) (IsLocalRing.closedPoint L) = w)
    (t : Sp k ⟶ Z) (ht : m ≫ W.ι ≫ q = spMap κ ≫ t) (I : Ideal L)
    (hI : I = Ideal.span (Set.range fun i => (ptVal W m).hom (u i))) :
    spMap (Ideal.Quotient.mk I) ≫ m ≫ W.ι =
      spMap (Ideal.Quotient.mk I) ≫ spMap κ ≫ spMap ε ≫ m ≫ W.ι := by sorry
