-- Prove2me | Theorems.hex_65.hex_4b.Thm_MIPRE_Cost_Prog_repDecCore_runs
-- name    : MIPRE.Cost.Prog.repDecCore_runs
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-16T15:25:13.714599+00:00
-- url     : https://prove2.me/theorems/654b7dd3-4c00-4726-8228-7feb4b96ce4a
-- title:
--   Lemma repDecCore_runs of the MIP* = RE formalization
-- statement:
--   A statement of the module `MIPRE.Foundations.Repeat.DecMain` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The program of the repeated decider. The decider of `ComputeParrepVerifier` (`thm:parallel-repetition`; `planning/repetition-verifier.md`, R3(c)) as a program of the ambient model, before the s-m-n construction. On `((S̄, D̄, λ, τ, β), (n, x, y, a, b))` it 1. sanitizes `x, y, a, b` into bit strings (`bitsProg`: every element read as a bit), so that the rest of the program is total on every datum; 2. computes, in unary, `s = s(n)` from `S̄`, `m = τ(|λ| + |n|)`, the repetition count `k = 2^m`, the question length `k s`, and the parse length `B = 2^{β(|λ| + |n|)}`; 3. checks `|x| = |y| = k s`…
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.Cost
--   open MIPRE.Cost.Prog
--   open MIPRE.Cost.Data
--
--   theorem MIPRE.Cost.Prog.repDecCore_runs {univ : Prog} (hU : univ.WellScoped 1) (sP dP lamD tauD betaD nD xD yD aD bD : Data)
--       {r : Data} {t : ℕ}
--       (h : Eval [decInput sP dP lamD tauD betaD nD xD yD aD bD] (decMain univ) r t) :
--       Eval [Data.cons (decParams sP dP lamD tauD betaD) (.cons nD (.cons xD (.cons yD (.cons aD bD))))]
--         (repDecCore univ) r
--         (t + 2 * (sP.size + dP.size + lamD.size + tauD.size + betaD.size + nD.size + xD.size +
--           yD.size + aD.size + bD.size) + 40)
--   ```
--
--   **Formalization Note** `MIPRE.Cost.Prog.repDecCore_runs` is declared in `MIPRE/Foundations/Repeat/DecMain.lean`, lines 507–542. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Repeat/DecMain.lean#L507-L542

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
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
import Definitions.hex_27.hex_87.Def_MIPRE_Foundations_Repeat_MapLoop
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_06.hex_2c.Def_MIPRE_Foundations_Repeat_Sampler
import Definitions.hex_e0.hex_49.Def_MIPRE_Foundations_CL_Repeat
import Definitions.hex_7f.hex_2c.Def_MIPRE_Foundations_Repeat_Bits
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_50.hex_f1.Def_MIPRE_Foundations_Repeat_DecLoop
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial
import Definitions.hex_4b.hex_49.Def_MIPRE_Foundations_Repeat_DecMain

open MIPRE
open MIPRE.Cost
open MIPRE.Cost.Prog
open MIPRE.Cost.Data

theorem MIPRE.Cost.Prog.repDecCore_runs {univ : Prog} (hU : univ.WellScoped 1) (sP dP lamD tauD betaD nD xD yD aD bD : Data)
    {r : Data} {t : ℕ}
    (h : Eval [decInput sP dP lamD tauD betaD nD xD yD aD bD] (decMain univ) r t) :
    Eval [Data.cons (decParams sP dP lamD tauD betaD) (.cons nD (.cons xD (.cons yD (.cons aD bD))))]
      (repDecCore univ) r
      (t + 2 * (sP.size + dP.size + lamD.size + tauD.size + betaD.size + nD.size + xD.size +
        yD.size + aD.size + bD.size) + 40) := by sorry
