-- Prove2me | Theorems.hex_d7.hex_d2.Thm_GlobalTheory_CharPair_pair_fockAct1_embS_up
-- name    : GlobalTheory.CharPair.pair_fockAct1_embS_up
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:41:51.492507+00:00
-- url     : https://prove2.me/theorems/d7d2fe59-a6ab-5c1a-8752-d0ce51d6b7ab
-- title:
--   Char Pair: pair fock Act1 emb S up
-- statement:
--   The Char Pair construction uses the pair fock Act1 emb S up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedUpper.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedUpper.lean#L27-L43

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_ef.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair

theorem GlobalTheory.CharPair.pair_fockAct1_embS_up : ∀ (P Q S : ℕ) (h : Q ≤ S) (k' : ℕ) (a : Fin P) (b : Fin Q) (G : Mdl P Q) (f : Pol P Q 0 S), GlobalTheory.DefLift.BilFischer.pair (fockAct1 P Q 0 S (Eab (Sum.inl a) (Sum.inr b)) f) (embS P Q S h k' G) = GlobalTheory.DefLift.BilFischer.pair f (embS P Q S h k' (opS P Q S k' (Sum.inl a) (Sum.inr b) G)) := by sorry
