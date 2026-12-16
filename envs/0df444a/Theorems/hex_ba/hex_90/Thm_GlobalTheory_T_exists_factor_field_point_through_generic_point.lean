-- Prove2me | Theorems.hex_ba.hex_90.Thm_GlobalTheory_T_exists_factor_field_point_through_generic_point
-- name    : GlobalTheory.T.exists_factor_field_point_through_generic_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:11:20.365508+00:00
-- url     : https://prove2.me/theorems/ba906e9a-8808-5c86-a0e8-53cf74ccfc53
-- title:
--   T: exists factor field point through generic point
-- statement:
--   The T construction uses the exists factor field point through generic point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFactorFieldPointThroughGenericPointStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFactorFieldPointThroughGenericPointStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorFieldPointThroughGenericPoint
import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_f2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorFieldPointThroughGenericPointStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_factor_field_point_through_generic_point : ∀ (R : Type) [CommRing R] [IsDomain R] (M : Modif R) (L : Type) [Field L] (ρ : R →+* L) (y : Sp L ⟶ M.S), Function.Injective ρ → y ≫ M.π = spMap ρ → ∃ ga : FractionRing R →+* L, (∀ r, ga (algebraMap R _ r) = ρ r) ∧ y = spMap ga ≫ M.gp := by sorry
