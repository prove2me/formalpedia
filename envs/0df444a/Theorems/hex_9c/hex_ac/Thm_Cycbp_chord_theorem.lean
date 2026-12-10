-- Prove2me | Theorems.hex_9c.hex_ac.Thm_Cycbp_chord_theorem
-- name    : Cycbp.chord_theorem
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:00:44.311615+00:00
-- url     : https://prove2.me/theorems/9cacda52-5026-5dbf-8621-a1c552f07d4f
-- title:
--   A $k$-cycle with one chord is complete after $h - \lfloor j/2 \rfloor + 1$ rounds (Theorem 3.2, completion part)
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 5$ be odd and $2 \le j \le \tfrac{k-1}{2}$. Let $J(k,j)$ be the graph on $\{0, \dots, k-1\}$ consisting of the cycle $0, 1, \dots, k-1, 0$ and the chord $\{0, j\}$. Then the graph after $\tfrac{k-1}{2} - \lfloor j/2 \rfloor + 1$ rounds of the $C_k$-process started at $J(k,j)$ is the complete graph. The paper's Theorem 3.2 also asserts that the running time equals this number; that equality is not part of this statement.
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 3 (Graphs on exactly $k$ vertices), Theorem 3.2 (chord theorem), first assertion; proof in Appendix A.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

variable {k : ℕ}

theorem chord_theorem (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj2 : 2 ≤ j) (hjh : j ≤ (k - 1) / 2) :
    JJ k j ((k - 1) / 2 - j / 2 + 1) = ⊤ := by sorry

end Cycbp
