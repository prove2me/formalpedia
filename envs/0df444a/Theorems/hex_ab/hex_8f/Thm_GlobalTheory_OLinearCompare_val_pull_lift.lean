-- Prove2me | Theorems.hex_ab.hex_8f.Thm_GlobalTheory_OLinearCompare_val_pull_lift
-- name    : GlobalTheory.OLinearCompare.val_pull_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:58:02.372059+00:00
-- url     : https://prove2.me/theorems/ab8f8359-7d25-5a40-b4d6-2f2f4fffd94e
-- title:
--   OLinear Compare: val pull lift
-- statement:
--   The OLinear Compare construction uses the val pull lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/OLinearIffIsOLinear.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/OLinearIffIsOLinear.lean#L48-L54

import Mathlib
import Definitions.hex_f2.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegOUnif
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_OLinearMaps
import Definitions.hex_e3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordEndRatioDescends
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OLinearIffIsOLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.OLinearCompare
open GlobalTheory.IndefiniteRowSideFullHecke.OLinearMaps GlobalTheory.TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.OLinearCompare.val_pull_lift {b b' : D.P.A ⟶ D.P.A}
    (u : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A b' b) rosatiε)) (χ : D.X)
    {T Z : Over (Spec (CommRingCat.of R))} (p : T ⟶ D.P.A) (x : Z ⟶ T) {z : Z.left} {J}
    (hJ : Good D.P.L z J) :
    val (LB.pullGen D.P.L _ _ u (lift (toUnit T ≫ D.c χ) p).left) x.left z J =
      val₂ u z J (toUnit Z ≫ D.c χ) (x ≫ p) := by sorry
