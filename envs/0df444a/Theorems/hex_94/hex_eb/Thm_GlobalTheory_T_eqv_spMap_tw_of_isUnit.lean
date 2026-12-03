-- Prove2me | Theorems.hex_94.hex_eb.Thm_GlobalTheory_T_eqv_spMap_tw_of_isUnit
-- name    : GlobalTheory.T.eqv_spMap_tw_of_isUnit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:42:29.257801+00:00
-- url     : https://prove2.me/theorems/94eb42f5-68aa-5270-8ae1-e9bfe7b32eb7
-- title:
--   T: eqv sp Map tw of is Unit
-- statement:
--   The T construction uses the eqv sp Map tw of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShEqvTwStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShEqvTwStatement.lean#L7-L8

import Mathlib
import Definitions.hex_16.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShEqvTw
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f4.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShEqvTwStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eqv_spMap_tw_of_isUnit : ∀ (q : ℕ) (i : ℤ) (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B), SH A → SH B → IsUnit (q : A) → Eqv _ (spMap φ) (tw q i) := by sorry
