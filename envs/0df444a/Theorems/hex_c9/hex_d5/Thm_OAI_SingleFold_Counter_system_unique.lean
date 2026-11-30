-- Prove2me | Theorems.hex_c9.hex_d5.Thm_OAI_SingleFold_Counter_system_unique
-- name    : OAI.SingleFold.Counter.system_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T17:47:04.352987+00:00
-- url     : https://prove2.me/theorems/c9d59047-4078-4b98-8bcb-7dca8843e1c5
-- title:
--   The counter system has at most one solution
-- statement:
--   Consider a counter machine with finite sets of states $Q$ and counters $J$ (each instruction halts, increments a counter, or tests a counter and decrements it if nonzero), an input $d\in\mathbb{N}^J$, and a witness $v$ satisfying the counter system: base $B=2^w=4b$, length $k>0$, packed state indicators $\mathrm{state}_q$, packed branch indicators $\mathrm{zero}_q,\mathrm{dec}_q$ of test states, packed counter histories $\mathrm{counter}_j$, and the polynomial and binary-domination conditions linking them. Write $\mathrm{digit}(x,t)=\lfloor x/B^t\rfloor\bmod B$, and let $\mathrm{inc}_j,\mathrm{dec}_j$ be the sums of the arc indicators that increment, resp. decrement, counter $j$. If $v$ and $u$ are two witnesses satisfying the counter system for the same machine and input $d$, then
--   $$
--   v=u .
--   $$
--
--   This is what makes the arithmetization single-fold: every coordinate of the witness is determined by the halting run.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/SingleFold/CounterRecords.lean#L389-L455

import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth
import Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell
import Definitions.hex_f1.hex_75.Def_OAI_NumberTheory_SingleFold_Power
import Definitions.hex_ae.hex_40.Def_OAI_NumberTheory_SingleFold_Binary
import Definitions.hex_6a.hex_8d.Def_OAI_NumberTheory_SingleFold_Packed
import Definitions.hex_2e.hex_3d.Def_OAI_NumberTheory_SingleFold_CounterMachine

open OAI OAI.SingleFold OAI.SingleFold.Counter
open Packed
variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq Q] [DecidableEq J]
variable {M : Machine Q J} {d : J → ℕ} {v : Witness Q J}

theorem OAI.SingleFold.Counter.system_unique {v u : Witness Q J} (hv : System M d v) (hu : System M d u) : v=u := by sorry
