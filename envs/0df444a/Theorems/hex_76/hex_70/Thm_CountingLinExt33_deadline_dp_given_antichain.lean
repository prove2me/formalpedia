-- Prove2me | Theorems.hex_76.hex_70.Thm_CountingLinExt33_deadline_dp_given_antichain
-- name    : CountingLinExt33.deadline_dp_given_antichain
-- status  : Open
-- author  : @ogiekako
-- created : 2026-12-01T13:35:22.076152+00:00
-- url     : https://prove2.me/theorems/76707ad5-fbbf-54db-a890-1a33278f1d56
-- title:
--   Weighted deadline DP on a RAM given any antichain
-- statement:
--   There exist a deterministic logarithmic-cost RAM program $\mathrm{prog}$ and constants $c, d \in \mathbb{N}$ such that for every finite poset $P$ on $\mathrm{Fin}\,n$ and every antichain $B \subseteq \mathrm{Fin}\,n$, given the closed strict order matrix of $P$ concatenated with the indicator vector of $B$, there is an orientation $P' \in \{P, P^{\mathrm{op}}\}$ satisfying
--   $$2 |\mathrm{upperCore}(P', B)| \le |\mathrm{lowerCore}(P', B)| + |\mathrm{upperCore}(P', B)|$$
--   such that $\mathrm{prog}$ halts within $c (n + 1)^d (1 + \mathrm{totalStates}(P', B))$ logarithmic-cost steps and outputs the linear extension count $e(P)$ in register $0$.
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n, Section 3.3 (Weighted deadline DP for any given antichain B)

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

open CountingLinExt33.Main MinrankTW
open scoped Classical

namespace CountingLinExt33

theorem deadline_dp_given_antichain :
    ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n)),
        IsAntichain (· < ·) (B : Set (Fin n)) →
        ∃ (P' : PartialOrder (Fin n)),
          (P' = P ∨ P' = dualOrder P) ∧
          2 * (upperCore P' B).card ≤ (lowerCore P' B).card + (upperCore P' B).card ∧
          HaltsWithin prog
            (inputMem (encodeOrder ⟨true, fun u v => decide (P.lt u v)⟩ ++
              List.ofFn (fun v : Fin n => if v ∈ B then 1 else 0)))
            (c * (n + 1) ^ d * (1 + totalStates P' B))
            (fun m => m 0 = extensionCount P) := by sorry

end CountingLinExt33
