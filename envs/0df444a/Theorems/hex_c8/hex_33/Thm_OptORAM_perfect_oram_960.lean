-- Prove2me | Theorems.hex_c8.hex_33.Thm_OptORAM_perfect_oram_960
-- name    : OptORAM.perfect_oram_960
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T20:05:25.37472+00:00
-- url     : https://prove2.me/theorems/c833b7a9-0aab-5270-8ef8-192332aeed6d
-- title:
--   Perfect ORAM with 963 registers and no oracle queries
-- statement:
--   The accepted perfect ORAM `OptORAM.perfect_oram` restated for a machine with 963 word registers (`Machine w 960`), with one additional conclusion: the machine never issues a random-oracle query. For every N ≥ 1 with N < 2^w there is such a machine whose execution of T accesses costs at most 2^1100·T·(⌈log₂N⌉+1)^3 memory accesses at addresses < 2^1100·(N+1), and which is perfectly (error 0) statistically secure. Used inside the OptORAMa headline to run the oblivious dictionary without colliding with hash-table oracle tags.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 9 (perfect ORAM for small levels); register-restricted variant of OptORAM.perfect_oram

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM

namespace OptORAM

open OblivRAM

/-- **Perfectly secure ORAM on 963 registers, without random-oracle queries (intermediate for
`OptORAM.optorama`).** The accepted `perfect_oram` with `963` instead of `1024` registers (so that
OptORAMa can run it next to its controller registers), and with one more conjunct: the machine
never issues a random-oracle query (its step is never `Op.query`), so its runs do not depend on the
oracle. For every `N ≥ 1` with `N < 2^w`: perfectly secure (error `0`), total cost at most
`2^1100 · T · (⌈log₂ N⌉ + 1)³` for `T` accesses, addresses `< 2^1100 · (N + 1)`. -/
theorem perfect_oram_960 (w N : ℕ) (hN : 1 ≤ N) (hNw : N < 2 ^ w) :
    ∃ (M : Machine w 960) (fuel : ℕ),
      CostBound N M fuel (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3)
        (2 ^ 1100 * (N + 1)) ∧
      StatSecure N M fuel (fun _ => 0) ∧
      ∀ (r : Regs w 960) (x : Fin 3 → Word w) (nx : Word w → Regs w 960),
        M.step r ≠ Op.query x nx := by
  sorry

end OptORAM
