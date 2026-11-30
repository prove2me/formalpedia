-- Prove2me | Theorems.hex_c0.hex_3a.Thm_RecoveryStorage3SUM_Tradeoff_interval_answers
-- name    : RecoveryStorage3SUM.Tradeoff.interval_answers
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:03:15.661648+00:00
-- url     : https://prove2.me/theorems/c03a8786-2a2e-512c-b761-a63fa60680cb
-- title:
--   Section 5.3, strengthened: $z_j-g_j\le\mathrm{count}(c)\le z_j$ decides more targets
-- statement:
--   Interval answers from uncertified runs. This strengthens the certified query procedure of Section 5.3 (Claim 5.2, p.16).
--
--   Fix a target $c$. For each run $j<J$ let $z_j=z_j(c)$ be the value computed by the query procedure, and let $g_j=\Phi(c)-\widehat\Phi(c)$ be the run's certification gap. Let $\mathrm{count}=\mathrm{count}_{A'\times B'}(c)\ge0$. Assume that every run satisfies
--   $$0\le z_j-\mathrm{count}\le g_j ,$$
--   which follows from Claims 4.9 and 5.1 in quantitative form. Then:
--
--   1. every run gives an interval containing the count: $z_j-g_j\le\mathrm{count}\le z_j$;
--   2. if $z_j-g_j>0$ for some run, then $\mathrm{count}>0$, and *yes* is the correct answer;
--   3. if $z_j\le0$ for some run, then $\mathrm{count}=0$, and *no* is the correct answer;
--   4. a certified run ($g_j=0$) gives $z_j=\mathrm{count}$ exactly.
--
--   Section 5.3 answers only from certified runs and reports failure for $c$ if no run is certified. By this statement, the procedure can also answer correctly from the combined interval $[\max_j(z_j-g_j),\ \min_jz_j]$. Failure is needed only when this interval contains both $0$ and a positive integer. The guarantee that every given answer is correct, for every data structure the preprocessing outputs, is preserved.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3 ('If some run j is certified for c, the answer for c is yes if z_j(c) > 0, and no otherwise ... If no run is certified for c, the data structure reports failure for c') and Claim 5.2, p.16; strengthened using the gap Phi(c) - Phi^(c) as an error bound

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Strengthening of the certified query procedure of Section 5.3 (Claim 5.2), p.16: suppose each
run `j` yields `z_j = z_j(c)` and the certification gap `g_j = Φ(c) - Φ̂(c)` with
`0 ≤ z_j - count ≤ g_j` (Claims 4.9 and 5.1, quantitatively). Then every run gives an interval
`[z_j - g_j, z_j]` containing `count = count_{A'×B'}(c) ≥ 0`; the answer *yes* is certain as soon
as some `z_j - g_j > 0`, the answer *no* as soon as some `z_j ≤ 0`, and a certified run
(`g_j = 0`) gives the exact count. So correct answers can be given beyond the certified runs. -/
theorem interval_answers (J : ℕ) (z g : Fin J → ℤ) (count : ℤ) (hcount : 0 ≤ count)
    (h : ∀ j, 0 ≤ z j - count ∧ z j - count ≤ g j) :
    (∀ j, z j - g j ≤ count ∧ count ≤ z j) ∧
      ((∃ j, 0 < z j - g j) → 0 < count) ∧
      ((∃ j, z j ≤ 0) → count = 0) ∧
      (∀ j, g j = 0 → z j = count) := by sorry

end RecoveryStorage3SUM.Tradeoff
