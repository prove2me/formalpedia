-- Prove2me | Theorems.hex_58.hex_3e.Thm_OptORAM_perfect_oram
-- name    : OptORAM.perfect_oram
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:16.286266+00:00
-- url     : https://prove2.me/theorems/583e1f9e-a5e7-59a6-bb6c-2501741222ac
-- title:
--   Theorem 4.8: perfectly secure ORAM with $O(\log^3 N)$ overhead and linear space
-- statement:
--   Let $w,N\in\mathbb N$ with $1\le N<2^w$. There is an ORAM machine $M$ with $1024$ word registers and a fuel bound $f$ such that
--
--   1. every completed execution of $T$ accesses, for every oracle and every coin outcome, makes at most
--   $$2^{1100}\cdot T\cdot(\lceil\log_2N\rceil+1)^3$$
--   memory accesses in total, all at addresses $<2^{1100}(N+1)$;
--   2. $M$ is **perfectly** secure: one simulator, given only $T$, makes the ideal history (correct answers, simulated traces) identically distributed to the real one, for every adaptive adversary and every $T$. In particular $M$ is always correct and never runs out of fuel.
--
--   The strict bound $N<2^w$ leaves one address value unused, so the machine can always tell a fresh request from its own halted register file (with $N=2^w$ the statement is false: counterexample at $w=1,N=2$).
--
--   This is the perfectly secure ORAM of Chan–Nayak–Shi (TCC 2018) with the perfect oblivious random permutation of Theorem 4.6, as used by OptORAMa for the oblivious dictionary of its smallest level and when the word size is small.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Theorem 4.8 (using Chan–Nayak–Shi, Perfectly Secure Oblivious Parallel RAM, TCC 2018, https://eprint.iacr.org/2018/364, and Theorem 4.6)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM

namespace OptORAM

open OblivRAM

/-- **Perfectly secure ORAM (Theorem 4.8, Chan–Nayak–Shi 2018), explicit constant.** For every
`N ≥ 1` with `N < 2^w` (one address value stays free, so a halted register file never looks like a fresh request) there is an ORAM machine with `1024` registers that is *perfectly* secure (error `0`, so in particular
always correct and never out of fuel), with total cost at most
`2^1100 · T · (⌈log₂ N⌉ + 1)³` for `T` accesses and addresses `< 2^1100 · (N + 1)` (linear space, as in the paper).
OptORAMa uses it for the oblivious dictionary of its smallest level and when `w` is small. -/
theorem perfect_oram (w N : ℕ) (hN : 1 ≤ N) (hNw : N < 2 ^ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      CostBound N M fuel (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3)
        (2 ^ 1100 * (N + 1)) ∧
      StatSecure N M fuel (fun _ => 0) := by
  sorry

end OptORAM
