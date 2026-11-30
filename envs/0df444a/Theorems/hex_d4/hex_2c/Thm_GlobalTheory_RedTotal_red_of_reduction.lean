-- Prove2me | Theorems.hex_d4.hex_2c.Thm_GlobalTheory_RedTotal_red_of_reduction
-- name    : GlobalTheory.RedTotal.red_of_reduction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:18:53.917833+00:00
-- url     : https://prove2.me/theorems/d42c80f0-690a-5028-bf6c-4689e1f3cf5d
-- title:
--   Red Total: red of reduction
-- statement:
--   The Red Total construction uses the red of reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUnitLevels.lean#L151-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUnitLevels.lean#L151-L164

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.RedTotal
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
variable {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : PreU I D A G) {S : Type} [CommRing S] {φ : R →+* S}
open FormalPoint

theorem GlobalTheory.RedTotal.red_of_reduction (x : Over.mk (spMap φ) ⟶ G) (g : GtPt D (Over.mk (spMap φ)))
    (h₁ : ∀ e, reduction I x e ≫ (U.gt e).pG.left = adicLevelι (I.map φ) (e + 1) ≫ g.b.left)
    (h₂ : ∀ e χ (Z : Scheme.{0}) (k : Z ⟶ _) z C, Good D.P.L z C →
      val ((U.gt e).t χ) (k ≫ reduction I x e) z C = val (g.s χ) (k ≫ adicLevelι (I.map φ) (e + 1)) z C) :
    U.Red x g := by sorry
