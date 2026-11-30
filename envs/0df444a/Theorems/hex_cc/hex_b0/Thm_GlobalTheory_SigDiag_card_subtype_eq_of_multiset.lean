-- Prove2me | Theorems.hex_cc.hex_b0.Thm_GlobalTheory_SigDiag_card_subtype_eq_of_multiset
-- name    : GlobalTheory.SigDiag.card_subtype_eq_of_multiset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:40.605475+00:00
-- url     : https://prove2.me/theorems/ccb089f4-301f-4789-88f3-fb0190105861
-- title:
--   Sig Diag: card subtype eq of multiset
-- statement:
--   The Sig Diag construction uses the card subtype eq of multiset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSubtypeEqOfMultiset.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSubtypeEqOfMultiset.lean#L18-L26

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_6b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSubtypeEqOfMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKTrip Finset
open GlobalTheory GlobalTheory.SigDiag

theorem GlobalTheory.SigDiag.card_subtype_eq_of_multiset {n : ℕ} {f g : Fin n → ℝ}
    (h : Multiset.map f univ.val = Multiset.map g univ.val) (P : ℝ → Prop) [DecidablePred P] :
    Fintype.card {i // P (f i)} = Fintype.card {i // P (g i)} := by sorry
