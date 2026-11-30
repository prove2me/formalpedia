-- Prove2me | Theorems.hex_b1.hex_ab.Thm_GlobalTheory_T_card_skew_trace_eq
-- name    : GlobalTheory.T.card_skew_trace_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:32.988461+00:00
-- url     : https://prove2.me/theorems/b1ab345b-f716-5ca0-a063-b92a655e5be2
-- title:
--   T: card skew trace eq
-- statement:
--   The T construction uses the card skew trace eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSkewTraceEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSkewTraceEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cf.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSkewTraceEq
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_94.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSkewTraceEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_skew_trace_eq : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q : ℕ), GoodRing S σ ϖ q → GoodForm S σ H → Nat.card (skewTr S σ H ϖ) = q ^ (Fintype.card n ^ 2 - 1) := by sorry
