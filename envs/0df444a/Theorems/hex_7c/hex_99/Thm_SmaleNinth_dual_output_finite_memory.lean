-- Prove2me | Theorems.hex_7c.hex_99.Thm_SmaleNinth_dual_output_finite_memory
-- name    : SmaleNinth.dual_output_finite_memory
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T11:57:32.316446+00:00
-- url     : https://prove2.me/theorems/7c999b40-ce7b-4872-a1c8-2bc9bde0e91f
-- title:
--   Publish a dual LP certificate from finitely addressed RAM cells
-- statement:
--   For a positive row count $m$, let the source pointer $a$ be at least $m$. The caller stores $a$ and $m$ in address registers $14$ and $15$ and the certificate entries at scalar addresses $a+2i$. One fixed fragment copies the entries to the public scalar output and sets the public tag registers to $1$ and $0$. The cost is at most $8(m-1)+10$ steps and any scalar invariant satisfied initially is preserved. The input contract specifies only finitely many addresses, so the fragment applies to ordinary executions from a finite input tape over any ordered field.
-- source:
--   https://github.com/openai/math/blob/main/lean/OAI/Optimization/LinearProgramming/Recovery/Publish.lean

import Definitions.hex_a9.hex_45.Def_OAILP_Recovery_Publish
import Definitions.hex_6a.hex_29.Def_OAILP_RAM_CallableBase

open OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable

theorem SmaleNinth.dual_output_finite_memory {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} (z : Memory K) (y : Fin m → K) (src : ℕ) (P : K → Prop)
    (safe : z.AllData P) (hm : 0 < m) (space : m ≤ src)
    (ptr : z.index 14 = src) (len : z.index 15 = m)
    (stored : ∀ i : Fin m, z.data (src + 2 * i.val) = y i) :
    ∃ t, (Fragment.ofBlock (.seq (.op (.addrConst 16 1))
        (.seq Recovery.Publish.block (.op (.addrConst 17 0))))).Run P z (8 * (m - 1) + 10) t ∧
      (∀ i : Fin m, t.data i.val = y i) ∧ t.index 16 = 1 ∧ t.index 17 = 0 := by sorry
