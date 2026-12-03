-- Prove2me | Theorems.hex_6f.hex_34.Thm_ExactPatternStream_ImplementationProof_matcher_pulses_exact
-- name    : ExactPatternStream.ImplementationProof.matcher_pulses_exact
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:45:54.81619+00:00
-- url     : https://prove2.me/theorems/6f34c56a-a658-5bfb-8729-e7d000d117eb
-- title:
--   Matcher report times characterize seeded match positions
-- statement:
--   Fix a nonempty pattern $P$ of length $m$, a text $T$ of length $m\le n\le 2m$, a hierarchy seed $s$ and a residual evaluation point $a$ modulo $p$. For every natural time $t$, the reporter operating on raw text events produces a pulse at $t$ exactly when the seeded matcher includes the signed starting position $t-m$:
--   $$
--   t\in\operatorname{matcherPulses}(P,s,a,n,\operatorname{raw}(T))
--   \quad\Longleftrightarrow\quad
--   t-m\in\operatorname{seededMatch}(P,T;s,a).
--   $$
--   The subtraction in the right-hand condition is taken in the integers. The pulse time counts raw text symbols consumed.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage/OnlineMatcher.lean, lines 20–33, matcher_pulses_exact.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof OnlineReport

theorem ExactPatternStream.ImplementationProof.matcher_pulses_exact {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) (t : ℕ) :
    t∈matcherPulses P s a T.length (rawEvents T) ↔ ((t:ℤ)-P.length)∈seededMatch P T (s,a) := by sorry
