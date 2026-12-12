-- Prove2me | Theorems.hex_92.hex_87.Thm_Ning2026AFK_f6_bounds
-- name    : Ning2026AFK.f6_bounds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:15:11.326369+00:00
-- url     : https://prove2.me/theorems/92871b3f-b780-5a00-945f-63e3be5b0cbb
-- title:
--   Bounds on $f(n,6)$
-- statement:
--   For $n\ge45$ there is a loopless multigraph of order $n$ with $5n+\lfloor(n-1)/44\rfloor-5$ edges and no nontrivial 6-divisible subgraph; every loopless multigraph of order $n\ge3$ with more than $7n-4$ edges has a nontrivial 6-divisible subgraph.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), Section 4, end

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem f6_bounds :
    (∀ n : ℕ, 45 ≤ n → ∃ G : LMG n (5 * n + (n - 1) / 44 - 5), ¬ G.HasDivSubgraph 6) ∧
      ∀ n m : ℕ, 3 ≤ n → 7 * n - 4 < m → ∀ G : LMG n m, G.HasDivSubgraph 6 := by sorry

end Ning2026AFK
