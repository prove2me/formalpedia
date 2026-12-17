-- Prove2me | Theorems.hex_b9.hex_1b.Thm_GlobalTheory_HomFixAff_exists_homFixRep_finiteType
-- name    : GlobalTheory.HomFixAff.exists_homFixRep_finiteType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:26:49.211865+00:00
-- url     : https://prove2.me/theorems/b91b4465-b46d-52ba-9b3a-03db27ad5141
-- title:
--   Hom Fix Aff: exists hom Fix Rep finite Type
-- statement:
--   The Hom Fix Aff construction uses the exists hom Fix Rep finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteTypeSchemeRepresentingPolarizedHoms.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteTypeSchemeRepresentingPolarizedHoms.lean#L15-L19

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_18.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixedPullbackRepresentableGlueOpenCoverStatement
import Definitions.hex_4e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalRepresentingSchemeHomFixedPullbackStatement
import Definitions.hex_98.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeSchemeRepresentingPolarizedHoms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HomFixAff

theorem GlobalTheory.HomFixAff.exists_homFixRep_finiteType : ∀ (Rg : Type) [CommRing Rg] [IsNoetherianRing Rg] (A B : Over (Sp Rg)) [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B] (L : LB A.left) (M : LB B.left), IsAbelianScheme A → IsAbelianScheme B → L.IsLB → M.IsLB → Out.Rigidified A L → Out.Rigidified B M → Out.RelAmple A L → Out.RelAmple B M → ∃ R : HomFixRep A B L M, QuasiCompact R.π ∧ IsSeparated R.π ∧ LocallyOfFiniteType R.π := by sorry
