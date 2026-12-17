-- Prove2me | Theorems.hex_a9.hex_29.Thm_GlobalTheory_T_exists_section_nonzeroLocus_eq_affineOpen
-- name    : GlobalTheory.T.exists_section_nonzeroLocus_eq_affineOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:11:06.998562+00:00
-- url     : https://prove2.me/theorems/a92978c0-06ca-5a33-9d2e-85285795b420
-- title:
--   T: exists section nonzero Locus eq affine Open
-- statement:
--   The T construction uses the exists section nonzero Locus eq affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleSectionNonzeroLocusEqAffineOpenAStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleSectionNonzeroLocusEqAffineOpenAStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ee.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleSectionNonzeroLocusEqAffineOpenA
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleSectionNonzeroLocusEqAffineOpenAStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_section_nonzeroLocus_eq_affineOpen : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ V : A.left.Opens, IsAffineOpen V → (∀ s : Sp R, ∃ x ∈ V, A.hom x = s) → ∃ M : LB A.left, M.IsLB ∧ ∃ s : LB.Sec M, Out.nonzeroLocus s = V := by sorry
