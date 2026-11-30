-- Prove2me | Theorems.hex_b1.hex_17.Thm_RecoveryStorage3SUM_Tradeoff_whp_runs
-- name    : RecoveryStorage3SUM.Tradeoff.whp_runs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:57:03.182222+00:00
-- url     : https://prove2.me/theorems/b117155c-7cfb-5f71-9c7a-a8a5260180e4
-- title:
--   Lemma 4.4: $(2\sqrt q)^J\le n^{-C}$ for $q\le 1/16$, $J\log 2\ge C\log n$
-- statement:
--   High probability from $J=\Theta(\log n)$ runs, Lemma 4.4, Section 4.1, p.11.
--
--   Let $n>0$, let $0\le q\le\tfrac1{16}$, let $C\in\mathbb R$, and let $J\in\mathbb N$ satisfy $J\log 2\ge C\log n$. Then
--
--   $$(2\sqrt q)^J\le n^{-C}.$$
--
--   In Lemma 4.4 each run is unclean for a fixed target with probability $q=O(1/\log^2 n)$, which is at most $1/16$ for large $n$. The runs are independent, and the probability that at least $J/2$ of them are unclean is at most $\binom{J}{\lceil J/2\rceil}q^{\lceil J/2\rceil}\le(2\sqrt q)^J$. With $J=\Theta(\log n)$ runs and a large enough constant, this is at most $n^{-C}$. This is the "with high probability" of Lemma 4.4, which then survives the union bound over the $n^{O(1)}$ possible targets.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.4 ('With high probability, every possible target has at least J/2 clean runs') and J = Theta(log n) runs (Section 3, p.6), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lemma 4.4, "with high probability", p.11: with per-run unclean probability `q ≤ 1/16`
(true for large `n`, as `q = O(1/log² n)`) and `J = Θ(log n)` runs with `J log 2 ≥ C log n`,
the tail bound `(2√q)^J` for "fewer than `J/2` clean runs" is at most `n^{-C}`. -/
theorem whp_runs (n q C : ℝ) (J : ℕ) (hn : 0 < n) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 16)
    (hJ : C * Real.log n ≤ J * Real.log 2) :
    (2 * Real.sqrt q) ^ J ≤ n ^ (-C) := by sorry

end RecoveryStorage3SUM.Tradeoff
