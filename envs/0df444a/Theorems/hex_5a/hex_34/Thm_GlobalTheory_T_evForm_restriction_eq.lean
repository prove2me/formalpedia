-- Prove2me | Theorems.hex_5a.hex_34.Thm_GlobalTheory_T_evForm_restriction_eq
-- name    : GlobalTheory.T.evForm_restriction_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:42:39.770134+00:00
-- url     : https://prove2.me/theorems/5a34ebdb-3f7b-5f4c-9b97-f05e44df13c4
-- title:
--   T: ev Form restriction eq
-- statement:
--   The T construction uses the ev Form restriction eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedOneFormEvaluationRestrictionEqStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedOneFormEvaluationRestrictionEqStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRestrictionEq
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRestrictionEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.evForm_restriction_eq : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), ∀ (U V : A.left.affineOpens) (a : Opposite.op U ⟶ Opposite.op V) (ξ : Ω[Sec (str A) U.1⁄ℂ]), ∀ z ∈ pre u.ex V.1, evForm u.ex V.1 z (p1 (OAff (str A)) a ξ) = evForm u.ex U.1 z ξ := by sorry
