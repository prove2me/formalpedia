-- Prove2me | Theorems.hex_9a.hex_8c.Thm_RecoveryStorage3SUM_FFT_congPipeline_correct
-- name    : RecoveryStorage3SUM.FFT.congPipeline_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:36:15.818369+00:00
-- url     : https://prove2.me/theorems/9a8c5956-d731-45d7-ba36-fe80c343450a
-- title:
--   The fixed-point FFT pipeline computes $\mathrm{cong}(r)$ exactly
-- statement:
--   Let $A,B$ be finite sets of integers listed without repetition, with $|A|,|B|\le n$, and let $p\ge1$. For every residue $r<p$, the fixed-point FFT pipeline of the definition `RecoveryStorage3SUM_FFT`, run with length bound $n$, returns
--
--   $$\mathrm{pipeline}(r)=\mathrm{cong}(r)=\bigl|\{(a,b)\in A\times B:\ a+b\equiv r \pmod p\}\bigr|.$$
--
--   The pipeline uses scale $S=2^{20}L^8(n+2)^8$ with $L=2^{\lceil\log_2 2p\rceil}$, half-angle twiddles, three Stockham transforms, and rounding.
--
--   This is the numerical half of Lemma 2.1. Integer arithmetic at polynomial precision computes the residue-class counts exactly: the accumulated rounding error stays below one half, so rounding recovers the exact linear convolution of the two residue histograms, and folding it modulo $p$ gives $\mathrm{cong}(r)$.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.1, p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_4c.hex_c0.Def_RecoveryStorage3SUM_FFT

set_option autoImplicit false

namespace RecoveryStorage3SUM.FFT

theorem congPipeline_correct (n p : ℕ) (as bs : List ℤ) (hp : 1 ≤ p) (has : as.Nodup)
    (hbs : bs.Nodup) (han : as.length ≤ n) (hbn : bs.length ≤ n) (r : ℕ) (hr : r < p) :
    congPipeline n p as bs r =
      (RecoveryStorage3SUM.Adaptive.congCount as.toFinset bs.toFinset p r : ℤ) := by sorry

end RecoveryStorage3SUM.FFT
