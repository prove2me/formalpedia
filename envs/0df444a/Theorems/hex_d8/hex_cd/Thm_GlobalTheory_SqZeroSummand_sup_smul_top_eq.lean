-- Prove2me | Theorems.hex_d8.hex_cd.Thm_GlobalTheory_SqZeroSummand_sup_smul_top_eq
-- name    : GlobalTheory.SqZeroSummand.sup_smul_top_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:26:56.140732+00:00
-- url     : https://prove2.me/theorems/d8cd39d2-8653-54f7-907e-4eb9ece5d15d
-- title:
--   Sq Zero Summand: sup smul top eq
-- statement:
--   The Sq Zero Summand construction uses the sup smul top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsComplOfAgreeModSqZeroIdeal.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsComplOfAgreeModSqZeroIdeal.lean#L17-L19

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsComplOfAgreeModSqZeroIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqZeroSummand
variable {R : Type} [CommRing R] (I : Ideal R) {C : Type 1} [AddCommGroup C] [Module R C]

theorem GlobalTheory.SqZeroSummand.sup_smul_top_eq {P Q : Submodule R C} (h : IsCompl P Q) :
    P ⊔ I • (⊤ : Submodule R C) = P ⊔ I • Q := by sorry
