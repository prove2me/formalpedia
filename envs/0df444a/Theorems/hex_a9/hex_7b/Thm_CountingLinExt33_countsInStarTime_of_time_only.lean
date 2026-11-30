-- Prove2me | Theorems.hex_a9.hex_7b.Thm_CountingLinExt33_countsInStarTime_of_time_only
-- name    : CountingLinExt33.countsInStarTime_of_time_only
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T11:48:06.232699+00:00
-- url     : https://prove2.me/theorems/a97b91f4-6074-5ea6-8d40-e679fd9fa8a4
-- title:
--   On the logarithmic-cost RAM, a time bound also bounds space up to a polynomial factor
-- statement:
--   Let $D$ be a class of labelled partial orders and let $B(n,P)\ge 1$ on that class. Suppose a single program on the published logarithmic-cost RAM outputs the exact number of linear extensions in register 0 on every valid order-matrix or DAG encoding of each $P$ in the class. Suppose its time bound in this cost model on those inputs is $c(n+1)^d B(n,P)$ for fixed $c,d$. Then the same counting problem satisfies the platform's simultaneous time and space bound in this model of the form $c'(n+1)^{d'}B(n,P)$.
--
--   Each write pays for the binary lengths of its destination and new value. The sum of address lengths and per-address maximum value lengths over the run is therefore at most the initial input footprint plus the total cost of the run. The input cost is polynomial in $n$. The proof uses the same program, with $c'=c+8$ and $d'=\max(d,4)$.
--
--   The deadline dynamic program in the cited application still needs a program that computes the count within the stated time bound.
-- source:
--   Derived resource lemma for the published CountingLinExt33_Machine and MinrankTW_RAM definitions. Application: Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725, §3.4 p. 6, platform target https://prove2.me/theorems/d425d94d-33bd-5c86-ba17-2cdb72cef40d. Contributed by Alexander Richard Towell (queelius). OpenAI Codex developed the resource argument and Lean formalization under his campaign direction.

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

open CountingLinExt33.Main MinrankTW

namespace CountingLinExt33

theorem countsInStarTime_of_time_only
    (dom : (n : ℕ) → PartialOrder (Fin n) → Prop)
    (bound : (n : ℕ) → PartialOrder (Fin n) → ℝ)
    (baseline : ∀ n P, dom n P → 1 ≤ bound n P)
    (halting : ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (P : PartialOrder (Fin n)) (a : OrderInput n), ValidInput P a → dom n P →
        HaltsWithin prog (inputMem (encodeOrder a)) ⌊polyBound c d n * bound n P⌋₊
          (fun mem => mem 0 = extensionCount P)) :
    CountsInStarTime dom bound := by sorry

end CountingLinExt33
