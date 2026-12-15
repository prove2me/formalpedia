-- Prove2me | Theorems.hex_7d.hex_08.Thm_CatalyticLib_countProg_spec
-- name    : CatalyticLib.countProg_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T21:23:52.025905+00:00
-- url     : https://prove2.me/theorems/7d086c5b-5ff7-5681-9f80-1204539df987
-- title:
--   Specification of the counting macro
-- statement:
--   A register machine here has registers of width $w$ bits, a read-only input $x$ with a head, a catalytic tape with its own head, and an output list. The program `countProg r` repeatedly increments register $r$ and moves the input head right, as long as the symbol under the head is `true`. Suppose the head sits at position $p+1$, the input symbols at positions $p, p+1, \dots, p+k-1$ are all `true`, the symbol at position $p+k$ is not `true`, and $r + k < 2^w$. Then the program halts with $r$ increased by exactly $k$ and the input head at $p+k+1$. Every other register, the catalytic tape and the output are unchanged, and the run takes at most $3k+3$ steps.
-- source:
--   Elementary register-program lemmas with no single source; stated for the register language of the platform's catalytic matching development, which compiles to the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_ac.hex_5b.Def_CatalyticLib_Frame

namespace CatalyticLib
open CatalyticMatching.General CatalyticMatching.Impl

/-- `countProg r` adds to `r` the length `k` of the run of `true`s starting at input position `p` (head at `p + 1`), leaves the head at `p + k + 1`, changes no other register, keeps the tape and output, and runs in at most `3 * k + 3` steps. -/
theorem countProg_spec {R : ℕ} {x : List Bool} {w : ℕ} (r : Fin R) (s : St R) (p k : ℕ)
    (hp : s.ih = p + 1) (h1 : ∀ i < k, x[p + i]? = some true) (h2 : x[p + k]? ≠ some true)
    (hv : s.reg r + k < 2 ^ w) :
    ∃ s' t, Exec x w (countProg r) s s' t ∧ s'.reg r = s.reg r + k ∧ s'.ih = p + k + 1 ∧
      (∀ q, q ≠ r → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
      t ≤ 3 * k + 3 := by sorry

end CatalyticLib
