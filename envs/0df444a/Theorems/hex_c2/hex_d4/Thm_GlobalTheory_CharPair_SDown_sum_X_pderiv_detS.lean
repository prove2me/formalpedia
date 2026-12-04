-- Prove2me | Theorems.hex_c2.hex_d4.Thm_GlobalTheory_CharPair_SDown_sum_X_pderiv_detS
-- name    : GlobalTheory.CharPair.SDown.sum_X_pderiv_detS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:45:05.659462+00:00
-- url     : https://prove2.me/theorems/c2d48539-de69-5e02-813e-0c39f5e5347c
-- title:
--   SDown: sum X pderiv det S
-- statement:
--   The SDown construction uses the sum X pderiv det S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedLower.lean#L91-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedLower.lean#L91-L121

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.SDown
variable {P Q S : ℕ}

theorem GlobalTheory.CharPair.SDown.sum_X_pderiv_detS (h : Q ≤ S) (b b' : Fin Q) :
    ∑ c : Fin S, X ((Sum.inr b', Sum.inr c) : Ln P Q 0 S) * pderiv (Sum.inr b, Sum.inr c) (detS P Q S h) =
      if b' = b then detS P Q S h else 0 := by sorry
