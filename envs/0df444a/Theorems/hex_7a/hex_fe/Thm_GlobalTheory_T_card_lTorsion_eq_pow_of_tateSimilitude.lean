-- Prove2me | Theorems.hex_7a.hex_fe.Thm_GlobalTheory_T_card_lTorsion_eq_pow_of_tateSimilitude
-- name    : GlobalTheory.T.card_lTorsion_eq_pow_of_tateSimilitude
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:37.448078+00:00
-- url     : https://prove2.me/theorems/7afe3978-613f-5c49-8f3c-f9880660bb0c
-- title:
--   T: card l Torsion eq pow of tate Similitude
-- statement:
--   The T construction uses the card l Torsion eq pow of tate Similitude property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLTorsionEqPowOfTateSimilitudeStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLTorsionEqPowOfTateSimilitudeStatement.lean#L7-L10

import Mathlib
import Definitions.hex_fe.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLTorsionEqPowOfTateSimilitude
import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b8.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLTorsionEqPowOfTateSimilitudeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_lTorsion_eq_pow_of_tateSimilitude : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (k : Type) [Field k] (Q : Type) [Group Q]
    (act : D.O → Q → Q) (e : ℕ → Q → Q → kˣ → Prop) (I : GlobalTheory.UPel.HT.TateIsoO D k Q act e) (l : ℕ),
    l.Prime → l ≠ p → Nat.card {q : Q // q ^ l = 1} = l ^ (D.m * D.n * Module.finrank ℚ D.F) := by sorry
