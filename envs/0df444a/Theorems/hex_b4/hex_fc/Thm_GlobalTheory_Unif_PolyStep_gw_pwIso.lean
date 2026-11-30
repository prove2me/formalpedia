-- Prove2me | Theorems.hex_b4.hex_fc.Thm_GlobalTheory_Unif_PolyStep_gw_pwIso
-- name    : GlobalTheory.Unif.PolyStep.gw_pwIso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:31:06.61424+00:00
-- url     : https://prove2.me/theorems/b4fcbffa-9dc8-422d-a6c9-9ef4ed1fc877
-- title:
--   Poly Step: gw pw Iso
-- statement:
--   The Poly Step construction uses the gw pw Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsFormCorrection.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsFormCorrection.lean#L93-L95

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_17.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmpleStatement
import Definitions.hex_15.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionEqMulOfVanishingModElementStatement
import Definitions.hex_80.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFormCorrection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Unif GlobalTheory.Unif.PolyStep
open MvPolynomial
variable {X X' X'' Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']

theorem GlobalTheory.Unif.PolyStep.gw_pwIso {H : LB X} {H' : LB X'} {β : X' ⟶ X} (w : LB.Iso H' (H.pull β)) (t : ℤ) (r : Z ⟶ X') (z : Z)
    (j : H.ι) (k : H'.ι) : gw (pwIso w t) r z j k = gw w r z j k ^ t := by sorry
