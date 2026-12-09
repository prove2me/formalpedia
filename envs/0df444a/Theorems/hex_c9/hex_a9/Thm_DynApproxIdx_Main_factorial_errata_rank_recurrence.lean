-- Prove2me | Theorems.hex_c9.hex_a9.Thm_DynApproxIdx_Main_factorial_errata_rank_recurrence
-- name    : DynApproxIdx.Main.factorial_errata_rank_recurrence
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:33:44.900748+00:00
-- url     : https://prove2.me/theorems/c9a98871-a1d9-591d-96db-4a4b0fee781a
-- title:
--   Factorial solution of the shifted-rank errata search recurrence
-- statement:
--   Assume at most A lower-budget jobs per rank up to j+s in a collapsed traversal, and nonrecursive polynomial work in the starting rank. Prove an explicit binomial envelope and an integer factorial bound for every k and j bounded by L. The exponent of the polynomial local overhead is independent of the edit budget.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted recursive search complexity.

import Definitions.hex_f2.hex_2d.Def_DynApproxIdx_Main_ErrataRankBudget

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataRankBudget

theorem factorial_errata_rank_recurrence (T : ℕ → ℕ → ℕ) (A s B e : ℕ) (h : RankedWork T A s B e) (k j : ℕ) :
    T k j ≤ B*(j+s*k+1)^e * (A+1)^k * (j+(s+1)*k).choose k ∧
    ∀ L : ℕ, k ≤ L → j ≤ L →
      T k j * k.factorial ≤ B*((s+1)*L+1)^e * ((A+1)*(s+2))^k * L^k := by sorry
end DynApproxIdx.Main
