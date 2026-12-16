-- Prove2me | Theorems.hex_cd.hex_47.Thm_RamanujanLostNotebook_PartII_entry_1_4_6
-- name    : RamanujanLostNotebook.PartII.entry_1_4_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:43.490984+00:00
-- url     : https://prove2.me/theorems/cd47e5b4-14eb-42da-b32d-29e48aff8546
-- title:
--   Corrected even and odd quadratic decomposition
-- statement:
--   Differs from the printed source: the last series is equivalently indexed by `n + 1`, `n ≥ 0`, instead of positive indices. The formula follows the editors' displayed correction of the manuscript; its original formula is not reproduced on the page. The formula correction is Andrews–Berndt’s; our exclusions or equivalent indexing are separate. The original manuscript version is not asserted. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.4.6 (as corrected by Andrews and Berndt), printed p. 15 / PDF p. 26; lost notebook p. 16. For `|q| < 1` and every complex `a`: `(-a q; q)_∞/(-q; q)_∞ · ∑_{n ≥ 0} (a q; q)_n q^{n^2} / (q^2; q^2)_n = ∑_{n ≥ 0} (-1)^n (a^2 q^2; q^2)_{2n} q^{2n^2} / (q^4; q^4)_n - a ∑_{n ≥ 1} (a^2 q^2; q^2)_{n-1} (-q)^{n(n+1)/2} / (-q; -q)_{n-1}`, all three series converging. The last series is reindexed from `n ≥ 1` to `n + 1` with `n ≥ 0`. The book marks the entry as a corrected version of Ramanujan's claim but does not display the original, so only the editors' version is stated. All denominators are nonzero for `|q| < 1`; no hypothesis is added.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the last series is equivalently indexed by `n + 1`, `n ≥ 0`, instead of positive indices. The formula follows the editors' displayed correction of the manuscript; its original formula is not reproduced on the page. The formula correction is Andrews–Berndt’s; our exclusions or equivalent indexing are separate. The original manuscript version is not asserted. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.6, p. 15, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_6 (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (a * q) q n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
      Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
        q ^ (2 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) ∧
      Summable (fun n : ℕ => qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
        (-q) ^ ((n + 1) * (n + 2) / 2) / qPoch (-q) (-q) n) ∧
      qPochInf (-(a * q)) q / qPochInf (-q) q *
          (∑' n : ℕ, qPoch (a * q) q n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) =
        (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
            q ^ (2 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) -
          a * (∑' n : ℕ, qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
            (-q) ^ ((n + 1) * (n + 2) / 2) / qPoch (-q) (-q) n) := by sorry
end RamanujanLostNotebook.PartII
