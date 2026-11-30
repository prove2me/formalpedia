-- Prove2me | Theorems.hex_8a.hex_fb.Thm_MIPRE_TM_Interp_length_frameRepr_le
-- name    : MIPRE.TM.Interp.length_frameRepr_le
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T00:28:57.698662+00:00
-- url     : https://prove2.me/theorems/8afbe0be-9fb5-4ead-b03d-8caf9653bfa3
-- title:
--   Lemma length_frameRepr_le of the MIP* = RE formalization
-- statement:
--   A statement of the module `MIPRE.TM.Interp.Repr` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The tape representation of configurations. Values as their preorder bits (`S`), the control (`ctrlRepr`), the environment (`envRepr`, innermost value at the right end, `#`-separated), the frames (`frameRepr`) and the stack (`kontRepr`), as lists of symbols; and their lengths in terms of the sizes.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.TM
--   open MIPRE.TM.Interp
--   open MIPRE.Cost MIPRE.Cost.Machine
--
--   theorem MIPRE.TM.Interp.length_frameRepr_le {V L P : ℕ} {f : Frame} (h : FrameBound V L P f) :
--       (frameRepr f).length ≤ V + P + L * V + L + 4
--   ```
--
--   **Formalization Note** `MIPRE.TM.Interp.length_frameRepr_le` is declared in `MIPRE/TM/Interp/Repr.lean`, lines 149–188. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/TM/Interp/Repr.lean#L149-L188

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Sign.Defs
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_ce.hex_39.Def_MIPRE_TM_Interp_Instr
import Definitions.hex_09.hex_a8.Def_MIPRE_TM_Interp_Tape
import Definitions.hex_17.hex_7c.Def_MIPRE_TM_Interp_Repr

open MIPRE
open MIPRE.TM
open MIPRE.TM.Interp
open MIPRE.Cost MIPRE.Cost.Machine

theorem MIPRE.TM.Interp.length_frameRepr_le {V L P : ℕ} {f : Frame} (h : FrameBound V L P f) :
    (frameRepr f).length ≤ V + P + L * V + L + 4 := by sorry
