-- Prove2me | Theorems.hex_af.hex_a4.Thm_GlobalTheory_ProjNormal_exists_relAmple_of_affine
-- name    : GlobalTheory.ProjNormal.exists_relAmple_of_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:42:08.617671+00:00
-- url     : https://prove2.me/theorems/afa4fb40-e758-5699-8cb9-e10279ee5817
-- title:
--   Proj Normal: exists rel Ample of affine
-- statement:
--   The Proj Normal construction uses the exists rel Ample of affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRelAmpleOfAffineOpenMeetsFibres.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRelAmpleOfAffineOpenMeetsFibres.lean#L12-L15

import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleSectionNonzeroLocusEqAffineOpenAStatement
import Definitions.hex_62.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfAffineNonzeroLocusAbelianSchemeNoetherStatement
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_82.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelAmpleOfAffineOpenMeetsFibres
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
open GlobalTheory GlobalTheory.ProjNormal

theorem GlobalTheory.ProjNormal.exists_relAmple_of_affine : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ V : A.left.Opens, IsAffineOpen V → (∀ s : Sp R, ∃ x ∈ V, A.hom x = s) → ∃ L : LB A.left, L.IsLB ∧ Out.RelAmple A L := by sorry
