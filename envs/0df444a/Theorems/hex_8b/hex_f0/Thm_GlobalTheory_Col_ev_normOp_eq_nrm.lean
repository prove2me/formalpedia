-- Prove2me | Theorems.hex_8b.hex_f0.Thm_GlobalTheory_Col_ev_normOp_eq_nrm
-- name    : GlobalTheory.Col.ev_normOp_eq_nrm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:00:07.546828+00:00
-- url     : https://prove2.me/theorems/8bf06930-873c-5d3c-9c24-75665633d7dc
-- title:
--   Col: ev norm Op eq nrm
-- statement:
--   The Col construction uses the ev norm Op eq nrm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvNormOpEqNrm.lean#L8-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvNormOpEqNrm.lean#L8-L79

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_98.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOneAddXPow
import Definitions.hex_c1.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvNormOpEqNrm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.Col

theorem GlobalTheory.Col.ev_normOp_eq_nrm (R : Type) [CommRing R] (p m : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m)
    (hR : IsAdicComplete (Ideal.span {(p : R)}) R) (h : PowerSeries R) :
    ev R p m (normOp p h) = nrm p m hm (ev R p (m + 1) h) := by sorry
