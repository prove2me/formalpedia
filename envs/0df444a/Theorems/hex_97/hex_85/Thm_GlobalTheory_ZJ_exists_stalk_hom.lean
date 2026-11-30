-- Prove2me | Theorems.hex_97.hex_85.Thm_GlobalTheory_ZJ_exists_stalk_hom
-- name    : GlobalTheory.ZJ.exists_stalk_hom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:48:34.474858+00:00
-- url     : https://prove2.me/theorems/978543ed-85f2-5e6b-91e5-8964d3ca4477
-- title:
--   ZJ: exists stalk hom
-- statement:
--   The ZJ construction uses the exists stalk hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L130-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L130-L140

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

theorem GlobalTheory.ZJ.exists_stalk_hom {X : Scheme.{0}} (W : X.Opens) (w : X) (hw : w ∈ W) {L : CommRingCat.{0}}
    [IsLocalRing L] (m : Spec L ⟶ W.toScheme) (hm : (m ≫ W.ι) (IsLocalRing.closedPoint L) = w) :
    ∃ ψ : X.presheaf.stalk w ⟶ L, IsLocalHom ψ.hom ∧ Spec.map ψ ≫ X.fromSpecStalk w = m ≫ W.ι ∧
      X.presheaf.germ W w hw ≫ ψ = ptVal W m := by sorry
