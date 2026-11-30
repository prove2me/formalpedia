-- Prove2me | Theorems.hex_76.hex_4e.Thm_GlobalTheory_AbDual_pull_mul_eq
-- name    : GlobalTheory.AbDual.pull_mul_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:22:48.710128+00:00
-- url     : https://prove2.me/theorems/764ee91b-8824-59af-b8c7-b9d1cd2afceb
-- title:
--   Ab Dual: pull mul eq
-- statement:
--   The Ab Dual construction uses the pull mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsAdditiveOfUniversal.lean#L146-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsAdditiveOfUniversal.lean#L146-L153

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S : Scheme.{0}} {A B T Y Z : Over S}
variable [GrpObj A] [GrpObj B]

theorem GlobalTheory.AbDual.pull_mul_eq {G : Over S} [GrpObj G] {L : LB G.left} (hL : L.IsLB) {x : T ⟶ G} {V : T.left.Opens}
    (hc : Triv ((Out.translDiff G L x).pull ((fst T G).left ⁻¹ᵁ V).ι)) (t : Y ⟶ T) (ht : ∀ z, t.left z ∈ V)
    (u : Y ⟶ G) : CechPic.pull ((t ≫ x) * u).left (cls L hL) = CechPic.pull u.left (cls L hL) := by sorry
