-- Prove2me | Theorems.hex_92.hex_8f.Thm_GlobalTheory_EtaleIsolate_isolate_maximal_among_primes_containing
-- name    : GlobalTheory.EtaleIsolate.isolate_maximal_among_primes_containing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:59:41.452215+00:00
-- url     : https://prove2.me/theorems/928f20ad-ca8f-5e43-83fe-51fab0fb4a1e
-- title:
--   Etale Isolate: isolate maximal among primes containing
-- statement:
--   The Etale Isolate construction uses the isolate maximal among primes containing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolateMaximalAmongPrimesContainingEtale.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolateMaximalAmongPrimesContainingEtale.lean#L85-L88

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

theorem GlobalTheory.EtaleIsolate.isolate_maximal_among_primes_containing : ∀ (B D : Type) [CommRing B] [IsDedekindDomain B] [CommRing D] [Algebra B D]
    [Algebra.Etale B D] (f : B), f ≠ 0 → ∀ (Q : Ideal D), Q.IsMaximal →
    ∃ g : D, g ∉ Q ∧ ∀ Q' : Ideal D, Q'.IsPrime → algebraMap B D f ∈ Q' → g ∉ Q' → Q' = Q := by sorry
