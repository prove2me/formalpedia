-- Prove2me | Theorems.hex_d8.hex_4c.Thm_MIPRE_Cost_Prog_kleeneProg_halts_of
-- name    : MIPRE.Cost.Prog.kleeneProg_halts_of
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-12T16:28:02.448981+00:00
-- url     : https://prove2.me/theorems/d84cc5b4-eb98-43dd-8242-a334082c2a31
-- title:
--   Backward run of the Kleene two-argument program $G$: a halting run comes from a run of $F(s(x,\mathrm{enc}(x)))$ on $v$
-- statement:
--   Programs of the ambient cost model (`Prog`) read their input as variable $0$ and are *closed* (`WellScoped 1`) when they read no other variable; $p(x) \Downarrow_t r$ (`p.Runs x r t`) says that $p$ run on the input $x$ halts with result $r$ at cost $t$ in the timed big-step semantics, and $\mathrm{size}(v)$ is the number of nodes of a datum $v$. Programs are encoded as data by their tree serialization $\mathrm{enc}(p)$, with $|p| := \mathrm{size}(\mathrm{enc}(p))$ (`esize`), and $s(p, d) = \mathtt{let}\ \mathtt{cons}(\mathtt{const}\ d, \mathtt{var}\ 0)\ \mathtt{in}\ p$ (`hardcode p d`) is the s-m-n map, running $p$ on the pair of the literal $d$ and its input. A *universal machine* $U = (u, P_U)$ (`UniversalMachine`) is a closed program $u$ with a polynomial $P_U \in \mathbb{N}[X]$ such that (i) whenever $c(v) \Downarrow_t r$ there is $t' \le P_U(|c| + \mathrm{size}(v) + t)$ with $u(\mathtt{cons}(\mathrm{enc}(c), v)) \Downarrow_{t'} r$ (`time_le`), and (ii) whenever $u(\mathtt{cons}(\mathrm{enc}(c), v)) \Downarrow_{t'} r$ there is $t$ with $c(v) \Downarrow_t r$ (`halts_of`). A *polynomial-time map on programs* $F$ (`PolyTimeFun Prog Prog`) is a function $F : \mathrm{Prog} \to \mathrm{Prog}$ with a closed program $\mathrm{code}_F$ and an explicit polynomial $T_F$ such that $\mathrm{code}_F(\mathrm{enc}(x)) \Downarrow_{t} \mathrm{enc}(F(x))$ for some $t \le T_F(|x|)$, for every $x$.
--
--   The two-argument program of the fixed-point construction is $G = \mathrm{kleeneProg}(u, F)$ (`kleeneProg`): on an input $\mathtt{cons}(\mathrm{enc}(x), v)$ it forms the pair $(\mathrm{enc}(x), \mathrm{enc}(x))$, applies the s-m-n program `smnProg` to obtain $\mathrm{enc}(s(x, \mathrm{enc}(x)))$, applies $\mathrm{code}_F$ to obtain $\mathrm{enc}(F(s(x, \mathrm{enc}(x))))$, pairs the result with $v$ and runs $u$ on that pair.
--
--   **Statement.** Let $U = (u, P_U)$ be a universal machine, $F$ a polynomial-time map on programs and $x$ a program, and write $e' := s(x, \mathrm{enc}(x))$. If $G(\mathtt{cons}(\mathrm{enc}(x), v)) \Downarrow_T r$ for some cost $T$, then
--
--   $$ \exists t,\quad F(e')(v) \Downarrow_t r . $$
--
--   This is the backward half of the fixed-point construction for the efficient Kleene recursion theorem (blueprint `lem:kleene`, [MNY, Lemma 2.3]): the fixed point halts only when its image does, with the same result. It enters `kleeneFix_halts_iff`, hence the input/output equivalence clause of `efficient_fixed_point`.
--
--   **Formalization Note**: The conclusion carries no time bound, by design: bounding the runs of $F(e')$ by those of $G$ would need a universal machine that is never faster than the program it simulates, a lower-bound clause that the formalization's `UniversalMachine` does not include (see the departure recorded at `efficient_fixed_point`).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Cost/Kleene.lean#L114-L144; internal lemma of the formalization of blueprint lem:kleene

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_c8.hex_6e.Def_MIPRE_Foundations_Cost_Loops
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_de.hex_62.Def_MIPRE_Foundations_Cost_Toolkit
import Definitions.hex_4c.hex_18.Def_MIPRE_Foundations_Cost_Machine
import Definitions.hex_b8.hex_3f.Def_MIPRE_Foundations_Cost_Codable
import Definitions.hex_92.hex_62.Def_MIPRE_Foundations_Cost_MachineData
import Definitions.hex_e3.hex_d4.Def_MIPRE_Foundations_Cost_Interpreter
import Definitions.hex_34.hex_54.Def_MIPRE_Foundations_Cost_MachineBound
import Definitions.hex_b6.hex_7e.Def_MIPRE_Foundations_Cost_Universal
import Definitions.hex_a9.hex_d0.Def_MIPRE_Foundations_Cost_Kleene

open MIPRE
open MIPRE.Cost
open MIPRE.Cost.Prog
open Polynomial

theorem MIPRE.Cost.Prog.kleeneProg_halts_of (U : UniversalMachine) (F : PolyTimeFun Prog Prog) (x : Prog)
    {v r : Data} {T : ℕ} (h : (kleeneProg U.univ F).Runs (.cons (encode x) v) r T) :
    ∃ t, (F (hardcode x (encode x))).Runs v r t := by sorry
