-- Prove2me | Theorems.hex_4c.hex_ba.Thm_BKMultiUnit_lemma_E_2
-- name    : BKMultiUnit.lemma_E_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:59.307978+00:00
-- url     : https://prove2.me/theorems/4cbafac3-4a91-591c-a19a-fb8b037df869
-- title:
--   Lemma E.2 — for r ∈ [1, 5/4], RevVCG_{n:n+t_n}(r) ≥ RevVCG_{n:n+t_n}(1) = n (n ≥ 594)
-- statement:
--   **Lemma E.2.** For any $n\ge594$ and $r\in[1,5/4]$, with $t_n=\lceil(e^{1/e}-1)n+1.05\ln n\rceil$,
--   $$\mathrm{RevVCG}_{n:n+t_n}(r)\ \ge\ \mathrm{RevVCG}_{n:n+t_n}(1)=n,$$
--   where $\mathrm{RevVCG}_{n:n+t_n}(r)$ is the VCG revenue with $n$ units and $n+t_n$ buyers whose values are i.i.d. from $F_{(0,r)}$.
--
--   Differences from the source:
--   - encoding: RevVCG_{n:n+t_n}(r): the VCG revenue (a real number) with n units, n + t_n buyers and values from F_(0,r) → revVCG n (n + tn n) (truncExp r), compared in ℝ≥0∞; reason: these revenues are finite, so the ℝ≥0∞ order is the real order; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma E.2, p. 38

import Mathlib
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_ef.hex_77.Def_BKMultiUnit_tn

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- **Lemma E.2** (Babaioff, Feng and Luo, arXiv:2602.11959v1, Lemma E.2, p. 38 (PDF p. 38)). For any
`n ≥ 594` and `r ∈ [1, 5/4]`, with `t_n ≜ ⌈(e^{1/e} − 1) n + 1.05 ln n⌉`,
`RevVCG_{n:n+t_n}(r) ≥ RevVCG_{n:n+t_n}(1) = n`.

Formalization Note. `RevVCG_{n:n+t_n}(r)` is `revVCG n (n + tn n) (truncExp r)`, the VCG revenue with
`n` units, `n + t_n` buyers and values from `F_(0,r)`; compared in `ℝ≥0∞` (both revenues are finite).
Both the inequality and the equality are asserted. -/
theorem lemma_E_2 (n : ℕ) (hn : 594 ≤ n) (r : ℝ) (hr : r ∈ Set.Icc (1 : ℝ) (5 / 4)) :
    revVCG n (n + tn n) (truncExp 1) ≤ revVCG n (n + tn n) (truncExp r) ∧
      revVCG n (n + tn n) (truncExp 1) = (n : ℝ≥0∞) := by sorry

end BKMultiUnit
