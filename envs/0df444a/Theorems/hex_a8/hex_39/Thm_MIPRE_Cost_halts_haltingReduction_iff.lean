-- Prove2me | Theorems.hex_a8.hex_39.Thm_MIPRE_Cost_halts_haltingReduction_iff
-- name    : MIPRE.Cost.halts_haltingReduction_iff
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-15T19:25:28.96461+00:00
-- url     : https://prove2.me/theorems/a8395bfb-9fe7-4d32-9309-c41dd5dc3705
-- title:
--   The polynomial-time halting reduction halts on the empty input exactly when the semidecider halts
-- statement:
--   Let $S$ be a program of the ambient model that is closed with one input (`S.WellScoped 1`: every variable is bound in a one-entry environment) and $z$ a bit string. `Halts p x` means $\exists\, r\, t,\ \mathrm{Eval}\ [x]\ p\ r\ t$: $p$ halts on the input $x$. `haltingReduction S : PolyTimeFun BitStr Prog` is the polynomial-time function $z \mapsto \mathrm{hardcode}\ (\mathrm{onLeft}\ S)\ (\mathrm{encode}\ z)$: `hardcode p d` is the s-m-n transformation, the program running $p$ on the pair `cons d input`, and `onLeft p` is the program that on an input `cons d v` runs $p$ on $d$ (and on `nil` halts with `nil`). Then
--
--   $$\mathrm{Halts}\ (\mathrm{haltingReduction}\ S\ z)\ \mathrm{nil} \iff \mathrm{Halts}\ S\ (\mathrm{encode}\ z).$$
--
--   With `exists_semidecider`, which turns an r.e. predicate on strings into such an $S$ halting exactly on its members, this gives `exists_polyTime_reduction`: every r.e. predicate on strings many-one reduces, in polynomial time, to halting on the empty input. This is the reduction the polynomial-time halting instance of the MIP* = RE argument consumes.
--
--   **Formalization Note** `haltingReduction S z` is definitionally `hardcode (Prog.onLeft S) (encode z)` (`haltingReduction_apply`); the `PolyTimeFun` structure carrying the program and its time bound is coerced to its function. `encode z` for a bit string is the list encoding `Data.ofList Data.ofBool z`, and `.nil` is the empty datum. The hypothesis `hS : S.WellScoped 1` is required and `S` is implicit; no running-time bound appears in the statement, which is about halting only.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Cost/ManyOne.lean#L43-L64

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_de.hex_62.Def_MIPRE_Foundations_Cost_Toolkit
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_4c.hex_18.Def_MIPRE_Foundations_Cost_Machine
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_c8.hex_6e.Def_MIPRE_Foundations_Cost_Loops
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_b8.hex_3f.Def_MIPRE_Foundations_Cost_Codable
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_92.hex_62.Def_MIPRE_Foundations_Cost_MachineData
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_e3.hex_d4.Def_MIPRE_Foundations_Cost_Interpreter
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_34.hex_54.Def_MIPRE_Foundations_Cost_MachineBound
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_b6.hex_7e.Def_MIPRE_Foundations_Cost_Universal
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_a9.hex_d0.Def_MIPRE_Foundations_Cost_Kleene
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_12.hex_52.Def_MIPRE_Foundations_Cost_FromPartrec
import Definitions.hex_4a.hex_af.Def_MIPRE_Foundations_Cost_FromPartrec_B
import Definitions.hex_e9.hex_c9.Def_MIPRE_Foundations_Cost_Partrec
import Definitions.hex_46.hex_3e.Def_MIPRE_Foundations_Cost_Partrec_B
import Definitions.hex_f6.hex_12.Def_MIPRE_Foundations_Cost_Semidecide
import Definitions.hex_58.hex_0b.Def_MIPRE_Foundations_Cost_ManyOne

open MIPRE
open MIPRE.Cost

theorem MIPRE.Cost.halts_haltingReduction_iff {S : Prog} (hS : S.WellScoped 1) (z : BitStr) :
    Halts (haltingReduction S z) .nil ↔ Halts S (encode z) := by sorry
