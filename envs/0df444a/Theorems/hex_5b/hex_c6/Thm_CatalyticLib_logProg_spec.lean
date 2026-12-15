-- Prove2me | Theorems.hex_5b.hex_c6.Thm_CatalyticLib_logProg_spec
-- name    : CatalyticLib.logProg_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T21:14:37.537759+00:00
-- url     : https://prove2.me/theorems/5bc69319-fca0-5955-b666-b791ee947cc3
-- title:
--   Specification of the logarithm macro
-- statement:
--   The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$ for a width $W$, a two-way input head, a head on the catalytic tape and an append-only output; a *state* records the registers, the two head positions, the catalytic tape and the output. Operations are increment, decrement, clear, move, add, subtract, shift left, shift right, head moves, a catalytic write and an emit; programs are built from operations by sequencing, conditionals and loops.
--
--   Let `src`, `dst`, `tmp` be registers with `dst` different from `tmp`, and let $s$ be a state in which register `src` holds a value below $2^W$. Then `logProg src dst tmp` halts from $s$ within $3\lfloor\log_2 \mathrm{src}\rfloor+6$ steps in a state in which `dst` holds $\lfloor\log_2 \mathrm{src}\rfloor$, every register other than `dst` and `tmp` is unchanged, and the input head, the catalytic tape and the output are unchanged.
--
--   **Formalization Note** `Nat.log 2 0 = 0`, so the statement needs no positivity hypothesis.
-- source:
--   Elementary register-program lemmas with no single source; stated for the register language of the platform's catalytic matching development, which compiles to the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros

namespace CatalyticLib
open CatalyticMatching.General CatalyticMatching.Impl

/-- `logProg src dst tmp` stores `Nat.log 2` of register `src` in `dst`, clobbers only `tmp`, leaves the heads, tape and output alone, and runs in `3 * log + 6` steps. -/
theorem logProg_spec {R : ℕ} {x : List Bool} {w : ℕ} (src dst tmp : Fin R) (hdt : dst ≠ tmp) (s : St R)
    (hv : s.reg src < 2 ^ w) :
    ∃ s' t, Exec x w (logProg src dst tmp) s s' t ∧ s'.reg dst = Nat.log 2 (s.reg src) ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out ∧ t ≤ 3 * Nat.log 2 (s.reg src) + 6 := by sorry

end CatalyticLib
