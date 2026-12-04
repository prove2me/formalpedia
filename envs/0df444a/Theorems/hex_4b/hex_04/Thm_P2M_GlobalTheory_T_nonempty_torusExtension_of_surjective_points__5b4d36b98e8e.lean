-- Prove2me | Theorems.hex_4b.hex_04.Thm_P2M_GlobalTheory_T_nonempty_torusExtension_of_surjective_points__5b4d36b98e8e
-- name    : P2M_GlobalTheory_T_nonempty_torusExtension_of_surjective_points__5b4d36b98e8e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:11:04.171838+00:00
-- url     : https://prove2.me/theorems/4b0401dc-87ba-5ff3-b380-1af9209e2406
-- title:
--   P2 M Global Theory T nonempty torus Extension of surjective points  5b4d36b98e8e: P2 M Global Theory T nonempty torus Extension of surjective points  5b4d36b98e8e
-- statement:
--   The P2 M Global Theory T nonempty torus Extension of surjective points  5b4d36b98e8e construction uses the P2 M Global Theory T nonempty torus Extension of surjective points  5b4d36b98e8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyTorusExtensionOfSurjectivePointsStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyTorusExtensionOfSurjectivePointsStatement.lean#L13-L14

import Mathlib
import Definitions.hex_4d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTorusExtensionOfSurjectivePoints
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_1d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTorusExtensionOfSurjectivePointsStatement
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
open GlobalTheory.SS
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_nonempty_torusExtension_of_surjective_points__5b4d36b98e8e : ∀ (k : Type) [Field k] [IsAlgClosed k] (G G₁ : Over (Sp k)) [GrpObj G] [GrpObj G₁], SmConn G₁ → Nonempty (TorusExtension G) → ∀ r : G ⟶ G₁, IsMonHom r → (∀ y : (𝟙_ (Over (Sp k)) ⟶ G₁), ∃ x : (𝟙_ (Over (Sp k)) ⟶ G), x ≫ r = y) → Nonempty (TorusExtension G₁) := by sorry

alias «GlobalTheory».«T».«nonempty_torusExtension_of_surjective_points'» := P2M_GlobalTheory_T_nonempty_torusExtension_of_surjective_points__5b4d36b98e8e
