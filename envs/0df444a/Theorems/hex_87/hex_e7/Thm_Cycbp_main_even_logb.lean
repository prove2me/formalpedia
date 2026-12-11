-- Prove2me | Theorems.hex_87.hex_e7.Thm_Cycbp_main_even_logb
-- name    : Cycbp.main_even_logb
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:10:20.780884+00:00
-- url     : https://prove2.me/theorems/87e7d412-349e-599b-9eeb-9dc8f365163a
-- title:
--   The maximum running time of the $C_k$-process for even $k \ge 6$, for every $n$
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. For every even $k \ge 6$ and every $n \ge k$: $$M_{C_k}(n) = \max\Bigl(\tfrac{k}{2} + 1,\ \bigl\lceil \log_{k-1}(2n + k^2 - 5k) \bigr\rceil\Bigr).$$
-- source:
--   No published source: this is a new result. Statement 17 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Cycbp

open SimpleGraph

theorem main_even_logb (k n : ℕ) (heven : Even k) (hk : 6 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n =
      max (k / 2 + 1) ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉₊ := by sorry

end Cycbp
