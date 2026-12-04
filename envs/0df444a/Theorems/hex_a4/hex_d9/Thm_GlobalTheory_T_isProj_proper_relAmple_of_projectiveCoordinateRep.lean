-- Prove2me | Theorems.hex_a4.hex_d9.Thm_GlobalTheory_T_isProj_proper_relAmple_of_projectiveCoordinateRep
-- name    : GlobalTheory.T.isProj_proper_relAmple_of_projectiveCoordinateRep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:02:53.730091+00:00
-- url     : https://prove2.me/theorems/a4d959e3-6cfd-5c7d-9ef4-a71b0a4bb4ad
-- title:
--   T: is Proj proper rel Ample of projective Coordinate Rep
-- statement:
--   The T construction uses the is Proj proper rel Ample of projective Coordinate Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsProjProperRelAmpleOfProjectiveCoordinateRepStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsProjProperRelAmpleOfProjectiveCoordinateRepStatement.lean#L12-L13

import Mathlib
import Definitions.hex_ac.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjProperRelAmpleOfProjectiveCoordinateRep
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_20.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjProperRelAmpleOfProjectiveCoordinateRepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM

theorem GlobalTheory.T.isProj_proper_relAmple_of_projectiveCoordinateRep : ∀ (R σ : Type) [CommRing R] [Finite σ] (I : Ideal (MvPolynomial σ R)) (Z : Over (Sp R)) (M : LB Z.left) (th : σ → M.Sec), ProjRep I Z.hom M th → IsProjOver Z.hom ∧ IsProper Z.hom ∧ Out.RelAmple Z M := by sorry
