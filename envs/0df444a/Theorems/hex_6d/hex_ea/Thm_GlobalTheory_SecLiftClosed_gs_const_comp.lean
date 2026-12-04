-- Prove2me | Theorems.hex_6d.hex_ea.Thm_GlobalTheory_SecLiftClosed_gs_const_comp
-- name    : GlobalTheory.SecLiftClosed.gs_const_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:29:10.393346+00:00
-- url     : https://prove2.me/theorems/6deadeca-bfae-5aaf-bd24-8664c4715ad7
-- title:
--   Sec Lift Closed: gs const comp
-- statement:
--   The Sec Lift Closed construction uses the gs const comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSectionLiftClosedBaseChangeOfH1Vanishes.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSectionLiftClosedBaseChangeOfH1Vanishes.lean#L29-L33

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_a7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsBasisBaseChangeH1VanishingStatement
import Definitions.hex_35.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionLiftClosedBaseChangeOfH1Vanishes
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
open GlobalTheory GlobalTheory.SecLiftClosed
variable {X Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']

theorem GlobalTheory.SecLiftClosed.gs_const_comp (q : Z ⟶ Spec (CommRingCat.of R')) (h : R →+* R') (z : Z) (a : R) :
    gs (q ≫ Spec.map (CommRingCat.ofHom h)) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a) =
      gs q z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom (h a)) := by sorry
