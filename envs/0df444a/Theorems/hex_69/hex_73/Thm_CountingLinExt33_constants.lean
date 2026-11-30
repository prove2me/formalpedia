-- Prove2me | Theorems.hex_69.hex_73.Thm_CountingLinExt33_constants
-- name    : CountingLinExt33.constants
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:25:00.682032+00:00
-- url     : https://prove2.me/theorems/697351c6-e6c7-569b-8506-fc8c569c2f4e
-- title:
--   §4–§5 — numerical constants: $(2^j+1)^{1/(j+1)}\le 33^{1/6}$, $10(6/5)^6<33$, $33^{1/6}<1.791$
-- statement:
--   1. $(2^{j}+1)^{1/(j+1)}\le 33^{1/6}$ for all $j\in\{1,2,3,4,5\}$.
--   2. $10\,(6/5)^{6}=93312/3125=29.85984<33$.
--   3. $33^{1/6}<1.79096<1.791$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), Lemma 7, p. 8 (last paragraph of the proof); proof of Theorem 1, p. 10

import Mathlib

namespace CountingLinExt33

theorem constants :
    (∀ j : ℕ, 1 ≤ j → j ≤ 5 →
      ((2 : ℝ) ^ j + 1) ^ ((1 : ℝ) / ((j : ℝ) + 1)) ≤ (33 : ℝ) ^ ((1 : ℝ) / 6)) ∧
    (10 * (6 / 5 : ℝ) ^ 6 = 93312 / 3125 ∧ (93312 / 3125 : ℝ) < 33) ∧
    ((33 : ℝ) ^ ((1 : ℝ) / 6) < 1.79096 ∧ (1.79096 : ℝ) < 1.791) := by sorry

end CountingLinExt33
