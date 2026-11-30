-- Prove2me | Theorems.hex_a1.hex_3b.Thm_MIPRE_Cost_Prog_powLoop_runs
-- name    : MIPRE.Cost.Prog.powLoop_runs
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-16T15:25:42.209215+00:00
-- url     : https://prove2.me/theorems/a13b6862-a1fe-4056-9b7e-e8d28bc1205f
-- title:
--   The power walk: e rounds, each prepending |bl| + |bn| copies of nil
-- statement:
--   A statement of the module `MIPRE.Foundations.Repeat.Prims` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Primitives of the repeated sampler and decider. Three loops of the ambient model that the programs of `thm:parallel-repetition` share (`planning/repetition-verifier.md`, R3(a)–(b)): * `powBody`: on the state `(e, bl, bn, acc)` — `e` a unary counter, `bl` and `bn` the bit lists of `λ` and `n`, `acc` a list — prepend `|bl| + |bn|` copies of `nil` to `acc`, `e` times (`powLoop_runs`). With `acc = []` the result is the unary numeral `e · (|λ| + |n|)`; with `acc` the numeral `1` it is the binary numeral `2^{e(|λ| + |n|)}`, the repetition count `k(n)` and the parse length `B(n)` of…
--
--   The power walk: `e` rounds, each prepending `|bl| + |bn|` copies of `nil`.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.Cost
--   open MIPRE.Cost.Prog
--   open MIPRE.Cost.Data
--
--   theorem MIPRE.Cost.Prog.powLoop_runs (e : ℕ) (bl bn acc : List Data) (env : Env) :
--       ∃ t ≤ powCost e (bl.length + bn.length)
--           ((Data.list bl).size + (Data.list bn).size + (Data.list acc).size),
--         Eval (powState e bl bn acc :: env) (.loop powBody)
--           (.list (List.replicate (e * (bl.length + bn.length)) .nil ++ acc)) t
--   ```
--
--   **Formalization Note** `MIPRE.Cost.Prog.powLoop_runs` is declared in `MIPRE/Foundations/Repeat/Prims.lean`, lines 322–376. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Repeat/Prims.lean#L322-L376

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Denumerable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_7c.hex_54.Def_MIPRE_Foundations_Halting_Lists
import Definitions.hex_8f.hex_7f.Def_MIPRE_Foundations_Halting_Lists_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_4f.hex_d9.Def_MIPRE_Foundations_Repeat_Prims

open MIPRE
open MIPRE.Cost
open MIPRE.Cost.Prog
open MIPRE.Cost.Data

theorem MIPRE.Cost.Prog.powLoop_runs (e : ℕ) (bl bn acc : List Data) (env : Env) :
    ∃ t ≤ powCost e (bl.length + bn.length)
        ((Data.list bl).size + (Data.list bn).size + (Data.list acc).size),
      Eval (powState e bl bn acc :: env) (.loop powBody)
        (.list (List.replicate (e * (bl.length + bn.length)) .nil ++ acc)) t := by sorry
