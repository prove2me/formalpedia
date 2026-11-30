-- Prove2me | Theorems.hex_79.hex_c0.Thm_GlobalTheory_AxSen_Ge_mono
-- name    : GlobalTheory.AxSen.Ge.mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:39:46.930959+00:00
-- url     : https://prove2.me/theorems/79c0395d-e431-4d1d-8d80-a3149f4bc092
-- title:
--   Ge: mono
-- statement:
--   The Ge construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeNatCastIff.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeNatCastIff.lean#L21-L24

import Mathlib
import Definitions.hex_c6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeNatCastIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AxSen
variable {K : Type} [Field K]
variable {A : ValuationSubring K} {ϖ : K}
variable {K : Type} [Field K]
variable {A : ValuationSubring K} {ϖ : K}

theorem GlobalTheory.AxSen.Ge.mono {w : K} {q q' : ℚ}
    (h : _root_.GlobalTheory.AxSen.Ge A ϖ w q) (hq : q' ≤ q) :
    _root_.GlobalTheory.AxSen.Ge A ϖ w q' := by sorry
