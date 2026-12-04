-- Prove2me | Theorems.hex_8a.hex_ea.Thm_GlobalTheory_torusExtension_of_surjective_of_dim_eq
-- name    : GlobalTheory.torusExtension_of_surjective_of_dim_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:17.12143+00:00
-- url     : https://prove2.me/theorems/8aea4dfa-c90f-567b-a451-a847516d1c6f
-- title:
--   Global Theory: torus Extension of surjective of dim eq
-- statement:
--   The Global Theory construction uses the torus Extension of surjective of dim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusExtensionOfSurjectiveOfDimEq.lean#L118-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusExtensionOfSurjectiveOfDimEq.lean#L118-L154

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMonHomFactorOfFlatSurjective
import Definitions.hex_ef.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodModelOfIsogeny
import Definitions.hex_ec.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsClosedImageOfIsClosedSubgroup
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIdPowEqOneOfIsFiniteOfFlat
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_1d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTorusExtensionOfSurjectivePointsStatement
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FlatAndSurjectiveOfSurjectivePointsStatement
import Definitions.hex_40.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFiniteKerOfSurjPointsSameDimensionStatement
import Definitions.hex_8a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionPointsDivisibleStatement
import Definitions.hex_d9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionOfSurjectiveOfDimEq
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
open GlobalTheory
open IsogenyOntoExtension RationalPoint

theorem GlobalTheory.torusExtension_of_surjective_of_dim_eq : ∀ (k : Type) [Field k] [IsAlgClosed k] (G G' : Over (Sp k)) [GrpObj G] [GrpObj G'] (g : ℕ), SmConn G → SmConn G' → SmoothOfRelativeDimension g G.hom → SmoothOfRelativeDimension g G'.hom → Nonempty (TorusExtension G') → ∀ i : G ⟶ G', IsMonHom i → (∀ y : (𝟙_ (Over (Sp k)) ⟶ G'), ∃ x : (𝟙_ (Over (Sp k)) ⟶ G), x ≫ i = y) → Nonempty (TorusExtension G) := by sorry
