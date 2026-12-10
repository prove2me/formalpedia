-- Prove2me | Theorems.hex_66.hex_48.Thm_GlobalTheory_AbelianPrim_abelianDeRham_free
-- name    : GlobalTheory.AbelianPrim.abelianDeRham_free
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T01:11:05.829021+00:00
-- url     : https://prove2.me/theorems/6648858e-3060-5c9d-9344-c1df43ff166b
-- title:
--   Abelian Prim: abelian De Rham free
-- statement:
--   The Abelian Prim construction uses the abelian De Rham free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullOverOneEqZero.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullOverOneEqZero.lean#L49-L50

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOverOneEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbelianPrim
variable {R : Type} [CommRing R]

theorem GlobalTheory.AbelianPrim.abelianDeRham_free (H : GlobalTheory.Published.AbelianDeRhamFree) : GlobalTheory.Published.AbelianDeRham.Free := by sorry
