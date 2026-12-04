-- Prove2me | Theorems.hex_57.hex_1b.Thm_GlobalTheory_CharPair_SDown_pderiv_t_aeval
-- name    : GlobalTheory.CharPair.SDown.pderiv_t_aeval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:08:39.37859+00:00
-- url     : https://prove2.me/theorems/571b603f-f1d0-5608-92d6-16e1161acba2
-- title:
--   SDown: pderiv t aeval
-- statement:
--   The SDown construction uses the pderiv t aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedLower.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedLower.lean#L138-L147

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

theorem GlobalTheory.CharPair.SDown.pderiv_t_aeval (b : Fin Q) (c : Fin S) (H : Mdl P Q) :
    pderiv ((Sum.inr b, Sum.inr c) : Ln P Q 0 S) (aeval (fun ab : Fin P × Fin Q => mS P Q S ab.1 ab.2) H) =
      ∑ a0 : Fin P, X (Sum.inl a0, Sum.inr c) * aeval (fun ab : Fin P × Fin Q => mS P Q S ab.1 ab.2) (pderiv (a0, b) H) := by sorry
