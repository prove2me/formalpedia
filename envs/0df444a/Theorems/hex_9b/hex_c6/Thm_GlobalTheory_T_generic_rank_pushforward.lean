-- Prove2me | Theorems.hex_9b.hex_c6.Thm_GlobalTheory_T_generic_rank_pushforward
-- name    : GlobalTheory.T.generic_rank_pushforward
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:10:39.768208+00:00
-- url     : https://prove2.me/theorems/9bc651b9-8dbf-59d8-a1ed-1ee51687c143
-- title:
--   T: generic rank pushforward
-- statement:
--   The T construction uses the generic rank pushforward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericRankPushforwardStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericRankPushforwardStatement.lean#L8-L9

import Mathlib
import Definitions.hex_22.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRankPushforward
import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_07.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRankPushforwardStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory.VB
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.generic_rank_pushforward : ∀ (T T' : Scheme.{0}) [IsIntegral T] [IsIntegral T'] (ρ : T' ⟶ T) (h : ρ (genericPoint T') ⤳ genericPoint T), (∀ V : T'.Opens, genericPoint T' ∈ V → ∃ U : T.Opens, genericPoint T ∈ U ∧ ρ ⁻¹ᵁ U ≤ V) → ∀ F : T'.Modules, genRank ((Scheme.Modules.pushforward ρ).obj F) = (letI := (T.presheaf.stalkSpecializes h ≫ ρ.stalkMap (genericPoint T')).hom.toAlgebra; Module.finrank T.functionField T'.functionField) * genRank F := by sorry
