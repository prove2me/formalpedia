-- Prove2me | Theorems.hex_86.hex_f7.Thm_GlobalTheory_MorAlgIdeal_exists_section
-- name    : GlobalTheory.MorAlgIdeal.exists_section
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:09:45.279777+00:00
-- url     : https://prove2.me/theorems/86f728e0-0560-5be5-a2d0-17187c42b981
-- title:
--   Mor Alg Ideal: exists section
-- statement:
--   The Mor Alg Ideal construction uses the exists section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomAlgebraisingThickeningsProjective.lean#L21-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomAlgebraisingThickeningsProjective.lean#L21-L92

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_66.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsClosedImmersion
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_70.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomAlgebraisingThickeningsProjective
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_MorAlg_exists_section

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
open GlobalTheory GlobalTheory.MorAlgIdeal
open GlobalTheory.MorAlg

theorem GlobalTheory.MorAlgIdeal.exists_section (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R)
    (hI : I ≠ ⊤) (hc : IsAdicComplete I R) (Y P : Over (Spec (CommRingCat.of R))) (q : P ⟶ Y)
    [IsSeparated q.left] [IsProper Y.hom] [Flat Y.hom] (hP : IsProjBy P.hom)
    (j : ∀ e, (thickObj R I e Y).left ⟶ P.left)
    (hq : ∀ e, j e ≫ q.left = pullback.fst Y.hom (thick R I e))
    (hj : ∀ e, thickMap R I e Y ≫ j (e + 1) = j e) :
    ∃ g : Y ⟶ P, ∀ e, pullback.fst Y.hom (thick R I e) ≫ g.left = j e := by sorry
