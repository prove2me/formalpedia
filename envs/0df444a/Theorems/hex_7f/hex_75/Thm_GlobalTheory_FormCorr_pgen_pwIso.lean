-- Prove2me | Theorems.hex_7f.hex_75.Thm_GlobalTheory_FormCorr_pgen_pwIso
-- name    : GlobalTheory.FormCorr.pgen_pwIso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:45:34.759739+00:00
-- url     : https://prove2.me/theorems/7f75446f-32da-5bd2-ab2d-2ef45880a242
-- title:
--   Form Corr: pgen pw Iso
-- statement:
--   The Form Corr construction uses the pgen pw Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFormCorrectionOfVanishingAfterBaseChange.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFormCorrectionOfVanishingAfterBaseChange.lean#L91-L99

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_00.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionsPowVeryAmpleAreFormsOfClosedFibreStatement
import Definitions.hex_a7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsBasisBaseChangeH1VanishingStatement
import Definitions.hex_79.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFormCorrectionOfVanishingAfterBaseChange
import Theorems.hex_3f.hex_b1.Thm_GlobalTheory_Degen_FormOnto_pgen_pwIso
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open GlobalTheory GlobalTheory.FormCorr
open MvPolynomial
variable {X X' Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']

theorem GlobalTheory.FormCorr.pgen_pwIso {H : LB X} {H' : LB X'} {β : X' ⟶ X} {w : LB.Iso H' (H.pull β)} (hw : PGen w) (t : ℤ) :
    PGen (pwIso w t) := by sorry
