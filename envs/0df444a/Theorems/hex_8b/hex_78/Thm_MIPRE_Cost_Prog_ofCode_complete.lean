-- Prove2me | Theorems.hex_8b.hex_78.Thm_MIPRE_Cost_Prog_ofCode_complete
-- name    : MIPRE.Cost.Prog.ofCode_complete
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-12T16:27:11.31747+00:00
-- url     : https://prove2.me/theorems/8b78d72a-5929-4800-9f4e-184c290c6e45
-- title:
--   Completeness of the `ToPartrec` translation: halting runs of $\mathrm{ofCode}(c)$ return values of $c$ on $v$
-- statement:
--   Mathlib's `Turing.ToPartrec.Code` is a small first-order language on lists of natural numbers, with the partial semantics $c.\mathrm{eval} : \mathrm{List}\,\mathbb{N} \to \mathrm{Part}(\mathrm{List}\,\mathbb{N})$: $\mathtt{zero'}(v) = 0 :: v$; $\mathtt{succ}(v) = [\mathrm{head}(v) + 1]$, the head of the empty list being $0$; $\mathtt{tail}(v) = \mathrm{tail}(v)$; $(\mathtt{cons}\,f\,fs)(v) = \mathrm{head}(f(v)) :: fs(v)$; $(\mathtt{comp}\,f\,g)(v) = f(g(v))$; $(\mathtt{case}\,f\,g)([]) = f([])$, $(\mathtt{case}\,f\,g)(0 :: v) = f(v)$, $(\mathtt{case}\,f\,g)((n+1) :: v) = g(n :: v)$; and $(\mathtt{fix}\,f)(v)$ is the least fixed point (`PFun.fix`) that returns $\mathrm{tail}(f(v))$ if $\mathrm{head}(f(v)) = 0$ and recurses on $\mathrm{tail}(f(v))$ otherwise. Write $w \in c.\mathrm{eval}(v)$ for "$c$ on $v$ is defined, with value $w$". In the ambient cost model, lists of naturals are encoded as $\mathtt{cons}$-chains of unary numerals, $\mathrm{encL}(v)$ (`encL`; the numeral $\bar k$ is the list of $k$ copies of $\mathtt{nil}$), and $p(x) \Downarrow_t r$ (`p.Runs x r t`) denotes a run of the program $p$ on the input $x$ with result $r$ at cost $t$. The translation $\mathrm{ofCode}$ (`Prog.ofCode`) maps each construct to a program of the model — `elim`s on the input for the primitives and for $\mathtt{case}$, `let_` binders with calls of the translated subprograms for $\mathtt{cons}$ and $\mathtt{comp}$, and a `loop` for $\mathtt{fix}$.
--
--   **Statement.** For every code $c$, list of naturals $v$, datum $r$ and cost $t$,
--
--   $$ \mathrm{ofCode}(c)\bigl(\mathrm{encL}(v)\bigr) \Downarrow_t r \;\Longrightarrow\; \exists w,\ r = \mathrm{encL}(w) \ \wedge\ w \in c.\mathrm{eval}(v) . $$
--
--   In particular the translated program halts on an encoded list only if $c$ is defined there, and its output is always an encoded list.
--
--   This is the converse of `ofCode_sound`; together they give `ofCode_halts_iff` and the halting bridge `exists_compile` for blueprint `lem:halting-form`. It is the direction that makes the reduction from Mathlib's halting problem *sound*: a code that does not halt compiles to a program that does not halt.
--
--   **Formalization Note**: The statement quantifies over an arbitrary result datum $r$ and asserts that it is an encoded list; the cost $t$ is only used as the measure of the strong induction in the `fix` case. The translation is computability-only, with no time bounds.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Cost/FromPartrec.lean#L234-L367; internal lemma of the formalization of blueprint lem:halting-form (the bridge from Mathlib's partial recursive functions into the model)

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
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
import Definitions.hex_12.hex_52.Def_MIPRE_Foundations_Cost_FromPartrec

open MIPRE
open MIPRE.Cost
open MIPRE.Cost.Prog
open Turing.ToPartrec (Code)

theorem MIPRE.Cost.Prog.ofCode_complete : ∀ (c : Code) (v : List ℕ) (r : Data) (t : ℕ),
    (ofCode c).Runs (encL v) r t → ∃ w, r = encL w ∧ w ∈ c.eval v := by sorry
