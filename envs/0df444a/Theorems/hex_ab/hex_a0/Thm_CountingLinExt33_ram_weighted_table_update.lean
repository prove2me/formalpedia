-- Prove2me | Theorems.hex_ab.hex_a0.Thm_CountingLinExt33_ram_weighted_table_update
-- name    : CountingLinExt33.ram_weighted_table_update
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T12:51:03.639993+00:00
-- url     : https://prove2.me/theorems/aba0983f-07a0-5437-8e21-78cdf503f79d
-- title:
--   A costed RAM block for one weighted table update
-- statement:
--   In the published logarithmic-cost RAM, start at the beginning of a ten-instruction block with the source address $a$, destination address $b$, and weight $w$ in registers 0, 1 and 2. Suppose $b\ge8$. After $7+4w$ steps the block falls through with the value at $b$ replaced by its old value plus $w$ times the old value at $a$. Registers 0 through 2 and every other address at least 8 retain their initial values.
--
--   If $B$ bounds the continuation address, the source and destination addresses, the weight, the source value and the final destination value, the total logarithmic cost is at most $(49+28w)\ell(B)$, with $\ell$ the published word-length function. The block works at the end of an arbitrary instruction prefix, with an arbitrary continuation. When $w\le n$ as in the deadline dynamic program, this gives a polynomial cost in $n$ and the word length for each weighted update.
-- source:
--   An instruction-level implementation of the weighted table update used in Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725, §3.3 pp. 4–5 and Fig. 1, in the published MinrankTW_RAM semantics. Manuscript hash 39412ca809373354a3204902e557fcbbf0ccc309475c4497e8c25ee9ef151825. Oka supplies the mathematical recurrence. Alexander Richard Towell directed the campaign, and OpenAI Codex designed the RAM block and formalized its cost.

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
open MinrankTW

namespace CountingLinExt33

theorem ram_weighted_table_update :
    ∃ (update : ℕ → List Instr), (∀ entry, (update entry).length = 10) ∧
      ∀ (head tail : List Instr) (mem : ℕ → ℕ) (B : ℕ),
        8 ≤ mem 1 → head.length + 10 ≤ B → mem 0 ≤ B → mem 1 ≤ B → mem 2 ≤ B →
        mem (mem 0) ≤ B → mem (mem 1) + mem 2 * mem (mem 0) ≤ B →
        let P := (head ++ update head.length) ++ tail
        let c : Config := ⟨head.length, mem⟩
        let steps := 7 + 4 * mem 2
        let out := run P c steps
        out.pc = head.length + 10 ∧ out.mem (mem 1) = mem (mem 1) + mem 2 * mem (mem 0) ∧
          (∀ i < 3, out.mem i = mem i) ∧ (∀ i, 8 ≤ i → i ≠ mem 1 → out.mem i = mem i) ∧
          runCost P c steps ≤ (49 + 28 * mem 2) * logLen B := by sorry
end CountingLinExt33
