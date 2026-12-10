-- Prove2me | Theorems.hex_c0.hex_aa.Thm_GlobalTheory_T_globalFunctionsAreConstant_abelianScheme_noetherian
-- name    : GlobalTheory.T.globalFunctionsAreConstant_abelianScheme_noetherian
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:23:34.956953+00:00
-- url     : https://prove2.me/theorems/c0aa6e3e-e402-521a-b20b-f9ae9302b5df
-- title:
--   T: global Functions Are Constant abelian Scheme noetherian
-- statement:
--   The T construction uses the global Functions Are Constant abelian Scheme noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalFunctionsAreConstantAbelianSchemeNoetheriaStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalFunctionsAreConstantAbelianSchemeNoetheriaStatement.lean#L11-L12

import Mathlib
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFunctionsAreConstantAbelianSchemeNoetheria
import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFunctionsAreConstantAbelianSchemeNoetheriaStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.globalFunctionsAreConstant_abelianScheme_noetherian : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → Const A.hom := by sorry
