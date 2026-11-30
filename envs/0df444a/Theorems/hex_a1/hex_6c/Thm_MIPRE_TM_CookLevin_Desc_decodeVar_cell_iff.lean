-- Prove2me | Theorems.hex_a1.hex_6c.Thm_MIPRE_TM_CookLevin_Desc_decodeVar_cell_iff
-- name    : MIPRE.TM.CookLevin.Desc.decodeVar_cell_iff
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T01:18:16.04558+00:00
-- url     : https://prove2.me/theorems/a16c23dd-d8cd-4a34-89c6-bb7568f4e14b
-- title:
--   Lemma decodeVar_cell_iff of the MIP* = RE formalization
-- statement:
--   A statement of the module `MIPRE.TM.CookLevin.Kinds` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The kinds of variables, on fields and as formulas. For the fields `F` of an index, the predicates `IsCell`, `IsHead`, … saying that `F` denotes a variable of that kind (with its range checks), the characterization of `decodeVar` by them (`decodeVar_cell_iff`, …), the numeric equality of two fields records (`Fields.numEq`, the same variable up to the aliasing of unused fields), and the formulas computing all of these on the field formulas of a literal (`isCellF`, `numEqF`, …) with their semantics (`planning/succinct-cook-levin.md`, S3).
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.TM
--   open MIPRE.TM.CookLevin
--   open MIPRE.TM.CookLevin.Desc
--   open MIPRE.SAT MIPRE.Cost Fml
--   variable (e G : ℕ)
--
--   theorem MIPRE.TM.CookLevin.Desc.decodeVar_cell_iff (F : Fields) (t : Fin (Sof e + 1)) (d : Tape 7 6) (p : Pos (Sof e))
--       (v : CellVal Interp.Sym) :
--       decodeVar e G F = some (.cell t d p v) ↔
--         IsCell e F ∧ F.t = t ∧ F.d = tapeCode d ∧ F.p = p ∧ F.v = symCode v
--   ```
--
--   **Formalization Note** `MIPRE.TM.CookLevin.Desc.decodeVar_cell_iff` is declared in `MIPRE/TM/CookLevin/Kinds.lean`, lines 128–180. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/TM/CookLevin/Kinds.lean#L128-L180

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.Language
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Set.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_0c.hex_e6.Def_MIPRE_Cslib_Foundations_Data_RelatesInSteps
import Definitions.hex_7d.hex_23.Def_MIPRE_Cslib_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_30.hex_06.Def_MIPRE_TM_MultiInput_Deterministic
import Definitions.hex_ea.hex_26.Def_MIPRE_TM_CookLevin_Local
import Definitions.hex_21.hex_e1.Def_MIPRE_Foundations_SAT_Tseitin
import Definitions.hex_24.hex_4a.Def_MIPRE_TM_CookLevin_Tableau
import Definitions.hex_ce.hex_39.Def_MIPRE_TM_Interp_Instr
import Definitions.hex_da.hex_04.Def_MIPRE_TM_Interp_Machine
import Definitions.hex_31.hex_4c.Def_MIPRE_TM_CookLevin_Layout
import Definitions.hex_37.hex_8e.Def_MIPRE_TM_CookLevin_FieldFml
import Definitions.hex_8b.hex_c7.Def_MIPRE_TM_CookLevin_Kinds

open MIPRE
open MIPRE.TM
open MIPRE.TM.CookLevin
open MIPRE.TM.CookLevin.Desc
open MIPRE.SAT MIPRE.Cost Fml
variable (e G : ℕ)

theorem MIPRE.TM.CookLevin.Desc.decodeVar_cell_iff (F : Fields) (t : Fin (Sof e + 1)) (d : Tape 7 6) (p : Pos (Sof e))
    (v : CellVal Interp.Sym) :
    decodeVar e G F = some (.cell t d p v) ↔
      IsCell e F ∧ F.t = t ∧ F.d = tapeCode d ∧ F.p = p ∧ F.v = symCode v := by sorry
