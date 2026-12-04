-- Prove2me | Theorems.hex_98.hex_0f.Thm_StrictBoundedRuns_band_state_card_le
-- name    : StrictBoundedRuns.band_state_card_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:21:43.6409+00:00
-- url     : https://prove2.me/theorems/980fc5fc-85e5-515b-9b19-c267e2df8a4f
-- title:
--   Counting the states of a short band by first-crossing words
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`: $x$ native and every guard along $w$ holds) and $K(w)=\sum_{a\in w}b_a$ (`wordClock`) from `collatzStrictBoundedRuns`.
--
--   A word $w$ is a *clock cutoff* for $k$ (`IsClockCutoff k w`) if $k\le K(w)$ and every proper prefix has clock below $k$; `clockCutoffWords k` is the finite set of all such words (`collatzStrictBoundedRunsEscape`, `collatzStrictBoundedRunsCycle`).
--
--   **Theorem.** Let $S$ be a finite set of integers in a band $[m,m+W]$ with $W<10\cdot 2^k$, and suppose each $y\in S$ has a word $w(y)$ that is a clock cutoff for $k$ and successful from $y$. Then
--
--   $$|S|\ \le\ |\mathrm{clockCutoffWords}(k)|.$$
--
--   The map $y\mapsto w(y)$ is injective on a band of this width, and its values lie in the finite family of minimal clock-cutoff words.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Theorem band_state_card_le.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

namespace StrictBoundedRuns

theorem band_state_card_le
    {m W k : ℕ} {S : Finset ℕ}
    (w : ℕ → List Letter)
    (hwidth : W < 10 * 2 ^ k)
    (hband : ∀ y ∈ S, m ≤ y ∧ y ≤ m + W)
    (hw : ∀ y ∈ S, IsClockCutoff k (w y) ∧ Successful (w y) y) :
    S.card ≤ (clockCutoffWords k).card := by sorry

end StrictBoundedRuns
