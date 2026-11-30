-- Prove2me | Theorems.hex_82.hex_39.Thm_GlobalTheory_T_ev_normOp_eq_nrm_ev_succ
-- name    : GlobalTheory.T.ev_normOp_eq_nrm_ev_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:02:05.981225+00:00
-- url     : https://prove2.me/theorems/8239685d-d49b-433e-a3ca-7a6df3a6a4cc
-- title:
--   T: ev norm Op eq nrm ev succ
-- statement:
--   The T construction uses the ev norm Op eq nrm ev succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvNormOpEqNrmStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvNormOpEqNrmStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c1.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvNormOpEqNrm
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvNormOpEqNrmStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ev_normOp_eq_nrm_ev_succ : ∀ (R : Type) [CommRing R] (p m : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m), IsAdicComplete (Ideal.span {(p : R)}) R → ∀ h : PowerSeries R, ev R p m (normOp p h) = nrm p m hm (ev R p (m + 1) h) := by sorry
