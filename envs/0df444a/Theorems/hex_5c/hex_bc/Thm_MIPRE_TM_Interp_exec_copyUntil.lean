-- Prove2me | Theorems.hex_5c.hex_bc.Thm_MIPRE_TM_Interp_exec_copyUntil
-- name    : MIPRE.TM.Interp.exec_copyUntil
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T01:22:53.628477+00:00
-- url     : https://prove2.me/theorems/5cbcbdcd-096b-4d38-82d7-1b992311c9f0
-- title:
--   Copy the l held from the head of src (none of whose symbols is m) onto dst, stopping with the src head on the m after it
-- statement:
--   A statement of the module `MIPRE.TM.Interp.Routines` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The routines: specifications of the instructions. Each instruction's specification is a reachability statement: from a configuration at the instruction's first phase, with the tapes it reads in a stated shape, a bounded number of steps leads to the configuration at the next instruction, with the stated effect on the tapes it touches and none on the others (`Untouched`).
--
--   Copy the `l` held from the head of `src` (none of whose symbols is `m`) onto `dst`,
--   stopping with the `src` head on the `m` after it.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.TM
--   open MIPRE.TM.Interp
--   open Turing MultiInputTM Phase
--   open MultiTapeTM (moveInputPos)
--   variable {input : Fin 7 → List Sym}
--
--   theorem MIPRE.TM.Interp.exec_copyUntil {k : ProgId} {pc : Fin maxPc} {m : Option Sym} {src dst : WT}
--       (hins : instrAt k pc = .copyUntil m src dst) (hpc : pc.val + 1 < maxPc) (hsd : src ≠ dst)
--       (l : List Sym) :
--       ∀ (c : Cfg input), c.state = at_ k pc → Holds (c.workTapes src) (c.workTapePos src) l →
--         (∀ s ∈ l, some s ≠ m) → c.workTapes src (c.workTapePos src + l.length) = m →
--       ∃ c', Reach c (l.length + 1) c' [] ∧ c'.state = next_ k pc hpc ∧ Untouched c c' [] [src, dst] ∧
--         c'.workTapes src = c.workTapes src ∧ c'.workTapePos src = c.workTapePos src + l.length ∧
--         Holds (c'.workTapes dst) (c.workTapePos dst) l ∧
--         (∀ q, (q < c.workTapePos dst ∨ c.workTapePos dst + l.length ≤ q) →
--           c'.workTapes dst q = c.workTapes dst q) ∧
--         c'.workTapePos dst = c.workTapePos dst + l.length
--   ```
--
--   **Formalization Note** `MIPRE.TM.Interp.exec_copyUntil` is declared in `MIPRE/TM/Interp/Routines.lean`, lines 467–535. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/TM/Interp/Routines.lean#L467-L535

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Computability.Language
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Sign.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Definitions.hex_0c.hex_e6.Def_MIPRE_Cslib_Foundations_Data_RelatesInSteps
import Definitions.hex_7d.hex_23.Def_MIPRE_Cslib_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_30.hex_06.Def_MIPRE_TM_MultiInput_Deterministic
import Definitions.hex_ce.hex_39.Def_MIPRE_TM_Interp_Instr
import Definitions.hex_da.hex_04.Def_MIPRE_TM_Interp_Machine
import Definitions.hex_09.hex_a8.Def_MIPRE_TM_Interp_Tape
import Definitions.hex_ef.hex_93.Def_MIPRE_TM_Interp_Reach
import Definitions.hex_b8.hex_9a.Def_MIPRE_TM_Interp_Routines

open MIPRE
open MIPRE.TM
open MIPRE.TM.Interp
open Turing MultiInputTM Phase
open MultiTapeTM (moveInputPos)
variable {input : Fin 7 → List Sym}

theorem MIPRE.TM.Interp.exec_copyUntil {k : ProgId} {pc : Fin maxPc} {m : Option Sym} {src dst : WT}
    (hins : instrAt k pc = .copyUntil m src dst) (hpc : pc.val + 1 < maxPc) (hsd : src ≠ dst)
    (l : List Sym) :
    ∀ (c : Cfg input), c.state = at_ k pc → Holds (c.workTapes src) (c.workTapePos src) l →
      (∀ s ∈ l, some s ≠ m) → c.workTapes src (c.workTapePos src + l.length) = m →
    ∃ c', Reach c (l.length + 1) c' [] ∧ c'.state = next_ k pc hpc ∧ Untouched c c' [] [src, dst] ∧
      c'.workTapes src = c.workTapes src ∧ c'.workTapePos src = c.workTapePos src + l.length ∧
      Holds (c'.workTapes dst) (c.workTapePos dst) l ∧
      (∀ q, (q < c.workTapePos dst ∨ c.workTapePos dst + l.length ≤ q) →
        c'.workTapes dst q = c.workTapes dst q) ∧
      c'.workTapePos dst = c.workTapePos dst + l.length := by sorry
