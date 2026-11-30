-- Prove2me | Theorems.hex_68.hex_b7.Thm_RecoveryStorage3SUM_Tradeoff_whp_partitions
-- name    : RecoveryStorage3SUM.Tradeoff.whp_partitions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:17:41.140702+00:00
-- url     : https://prove2.me/theorems/68b75dfc-8017-56f1-a92c-ef9eb77c63d9
-- title:
--   Lemma 4.7: $(2/3)^K\le n^{-C}$ for $K\log(3/2)\ge C\log n$
-- statement:
--   High probability from $K=\Theta(\log n)$ partitions, Lemma 4.7, Section 4.2, p.12.
--
--   Let $n>0$, $C\in\mathbb R$, and $K\in\mathbb N$ with $K\log\tfrac32\ge C\log n$. Then
--
--   $$\Bigl(\frac23\Bigr)^K\le n^{-C}.$$
--
--   In the proof of Lemma 4.7, a fixed first coordinate $a$ of $M_r$ is isolated in a fixed partition with probability at least $1/3$. The $K$ partitions are drawn independently, so $a$ is isolated in none of them with probability at most $(2/3)^K$. Since $K=\Theta(\log n)$ with a large enough constant, this is at most $n^{-C}$. This is the "w.h.p. $a$ is isolated in some partition" step, before the union bound over the at most $n$ first coordinates.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.7 ('The K partitions are drawn independently, so w.h.p a is isolated in some partition'), p.12; K = Theta(log n), Section 3.1, p.7

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lemma 4.7, "w.h.p. a is isolated in some partition", p.12: a first coordinate fails to be
isolated in each of the `K` independent partitions with probability at most `(2/3)^K`, and with
`K = Θ(log n)` partitions, `K log(3/2) ≥ C log n`, this is at most `n^{-C}`. -/
theorem whp_partitions (n C : ℝ) (K : ℕ) (hn : 0 < n) (hK : C * Real.log n ≤ K * Real.log (3 / 2)) :
    (2 / 3 : ℝ) ^ K ≤ n ^ (-C) := by sorry

end RecoveryStorage3SUM.Tradeoff
