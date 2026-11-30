-- Prove2me | Theorems.hex_54.hex_4f.Thm_GlobalTheory_EtaleIsolate_isArtinianRing_quot_span
-- name    : GlobalTheory.EtaleIsolate.isArtinianRing_quot_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:14.939495+00:00
-- url     : https://prove2.me/theorems/544fcc84-a47d-49e8-b1ef-a22d1d2c80ad
-- title:
--   Etale Isolate: is Artinian Ring quot span
-- statement:
--   The Etale Isolate construction uses the is Artinian Ring quot span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolateMaximalAmongPrimesContainingEtale.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolateMaximalAmongPrimesContainingEtale.lean#L24-L30

import Mathlib
import Definitions.hex_cb.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolateMaximalAmongPrimesContainingEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EtaleIsolate

theorem GlobalTheory.EtaleIsolate.isArtinianRing_quot_span (B : Type*) [CommRing B] [IsDedekindDomain B] (f : B)
    (hf : f ≠ 0) : IsArtinianRing (B ⧸ Ideal.span {f}) := by sorry
