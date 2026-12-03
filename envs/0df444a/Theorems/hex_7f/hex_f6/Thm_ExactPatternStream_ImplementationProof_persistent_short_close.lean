-- Prove2me | Theorems.hex_7f.hex_f6.Thm_ExactPatternStream_ImplementationProof_persistent_short_close
-- name    : ExactPatternStream.ImplementationProof.persistent_short_close
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:35:49.471303+00:00
-- url     : https://prove2.me/theorems/7ff68174-2ff7-52da-a99f-090fae599fe6
-- title:
--   A suspended short-key row closes at its true parse parent
-- statement:
--   Let $P$ and $T$ have lengths $1\le m\le n\le2m$ with $n\ge3$, over an alphabet of size $\sigma\le n^k$. Fix the hierarchy seed and a word width $w\ge2(64(k+1)+33)\ell(n)$, where $\ell$ is the integer logarithmic length used by the implementation. At a nonfinal level choose an emitted group of either parse. Its key fits the short-key width. The packed row contains the first $g-1$ children’s key and counter state, where $g$ is the group size, and the last child is supplied in the input register. Under the stated layout, address and calling conditions, the close routine reaches the chosen return address with
--
--   $$
--   z[37]=\operatorname{pack}(p),\qquad \operatorname{pc}(z)=\mathrm{ret},
--   $$
--
--   where $p$ is the actual next-level parent. The row contains the counter slots for the zero-padded group and the annotation updated on its final child. Bits outside the specified counter and footer interval and all stream cursors are preserved. The proof charges the writes at each clock.
-- source:
--   Derived word-RAM implementation lemma for P. Gawrychowski, W. Janczewski, C. Jin and J. Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). The instruction addresses and register conventions are specific to the accompanying Lean formalization, InProgress/Stage/ShortPersistentClose.lean, lines 66–165, persistent_short_close.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

theorem ExactPatternStream.ImplementationProof.persistent_short_close {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed))
    (pre post : Program) (ret : ℕ) (ω : ℕ→BitVec w) (base start : ℕ) (safe : 48≤ base) :
    PersistentShortClose P T seed j pre post ret ω base start := by sorry
