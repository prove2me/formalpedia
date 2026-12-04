-- Prove2me | Theorems.hex_ab.hex_aa.Thm_P2M_GlobalTheory_T_flat_and_surjective_of_surjective_points__8d5f597a6d29
-- name    : P2M_GlobalTheory_T_flat_and_surjective_of_surjective_points__8d5f597a6d29
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:43.34647+00:00
-- url     : https://prove2.me/theorems/abaa03a9-d509-57c7-9ac9-86ec68bfc5a6
-- title:
--   P2 M Global Theory T flat and surjective of surjective points  8d5f597a6d29: P2 M Global Theory T flat and surjective of surjective points  8d5f597a6d29
-- statement:
--   The P2 M Global Theory T flat and surjective of surjective points  8d5f597a6d29 construction uses the P2 M Global Theory T flat and surjective of surjective points  8d5f597a6d29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/FlatAndSurjectiveOfSurjectivePointsStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/FlatAndSurjectiveOfSurjectivePointsStatement.lean#L13-L14

import Mathlib
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FlatAndSurjectiveOfSurjectivePoints
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FlatAndSurjectiveOfSurjectivePointsStatement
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

theorem P2M_GlobalTheory_T_flat_and_surjective_of_surjective_points__8d5f597a6d29 : ∀ (k : Type) [Field k] [IsAlgClosed k] (G G' : Over (Sp k)) [GrpObj G] [GrpObj G'], SmConn G → SmConn G' → ∀ i : G ⟶ G', IsMonHom i → (∀ y : (𝟙_ (Over (Sp k)) ⟶ G'), ∃ x : (𝟙_ (Over (Sp k)) ⟶ G), x ≫ i = y) → Flat i.left ∧ Surjective i.left := by sorry

alias «GlobalTheory».«T».«flat_and_surjective_of_surjective_points'» := P2M_GlobalTheory_T_flat_and_surjective_of_surjective_points__8d5f597a6d29
