-- Prove2me | Theorems.hex_8a.hex_1d.Thm_StrictBoundedRuns_turn_BA_dvd
-- name    : StrictBoundedRuns.turn_BA_dvd
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T17:33:25.263411+00:00
-- url     : https://prove2.me/theorems/8a1d2f22-0df1-5637-a1f8-c5b3ff3cddc3
-- title:
--   At a B-to-A turn, 2^(11k) * 27 divides 139 x + 189
-- statement:
--   Use the guarded maps of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$, allowed when $v_2(81x+7)=11$, and $B(x)=(3^{10}x+5103)/2^{16}$, allowed when $v_2(81x+7)=16$ (`Guard`, `step`). A word is successful from $x$ (`Successful`) when every letter is allowed along its walk (`walk`). An $A$-run of length $k$ is the word $A^k$, a $B$-run is $B^k$.
--
--   **Theorem.** Let $x=B(w)$ be reached by an allowed $B$ step from a natural number $w$, and suppose the run $A^k$ is successful from $x$. Then
--
--   $$2^{11k}\cdot 27\ \Big|\ 139\,x+189 .$$
--
--   The power of $2$ comes from the coming $A$-run and the factor $27$ from the arriving $B$ step. Together with the fixed relation $6487(139x+189)-139(6487x-5103)=35\cdot2^{11}3^{3}$ this gives the exact integer equation satisfied at every turn of a strict cycle.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR17.lean, sha256 9abab655c3ea1ad86dfddfb510a0e5cc1c2fde0d66ee5a6280af15b44c5eb428. Original formalization of this contribution; no external source. Theorem turn_BA_dvd.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase

namespace StrictBoundedRuns

theorem turn_BA_dvd (k x w : ℕ)
    (hg : Guard Letter.B w) (hx : x = step Letter.B w)
    (h : Successful (List.replicate k Letter.A) x) :
    (2 : ℕ) ^ (11 * k) * 27 ∣ 139 * x + 189 := by sorry

end StrictBoundedRuns
