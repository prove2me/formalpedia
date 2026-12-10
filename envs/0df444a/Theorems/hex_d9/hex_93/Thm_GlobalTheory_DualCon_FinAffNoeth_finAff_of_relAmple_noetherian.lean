-- Prove2me | Theorems.hex_d9.hex_93.Thm_GlobalTheory_DualCon_FinAffNoeth_finAff_of_relAmple_noetherian
-- name    : GlobalTheory.DualCon.FinAffNoeth.finAff_of_relAmple_noetherian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T06:48:20.401186+00:00
-- url     : https://prove2.me/theorems/d993085a-2066-5a55-83fa-00326e8c1208
-- title:
--   Fin Aff Noeth: fin Aff of rel Ample noetherian
-- statement:
--   The Fin Aff Noeth construction uses the fin Aff of rel Ample noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSetsInAffineOpenAbelianSchemeRelAmple.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSetsInAffineOpenAbelianSchemeRelAmple.lean#L11-L13

import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_ef.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecializesMinimal
import Definitions.hex_18.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSetsInAffineOpenAbelianSchemeRelAmple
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
open GlobalTheory GlobalTheory.DualCon GlobalTheory.DualCon.FinAffNoeth

theorem GlobalTheory.DualCon.FinAffNoeth.finAff_of_relAmple_noetherian : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ (L : LB A.left), L.IsLB → Out.RelAmple A L → FinAff A.left := by sorry
