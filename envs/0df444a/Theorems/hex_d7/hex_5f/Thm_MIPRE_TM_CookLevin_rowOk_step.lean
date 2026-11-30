-- Prove2me | Theorems.hex_d7.hex_5f.Thm_MIPRE_TM_CookLevin_rowOk_step
-- name    : MIPRE.TM.CookLevin.rowOk_step
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T02:15:31.475604+00:00
-- url     : https://prove2.me/theorems/d75fd6b9-dcfe-43b3-80b3-36b80c919247
-- title:
--   A row encoding c is followed by a row encoding M.step c, when every window is locally consistent; the emission bits of the step are those of c
-- statement:
--   A statement of the module `MIPRE.TM.CookLevin.Sound` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Soundness of the Cook–Levin tableau. A satisfying assignment of the tableau formula comes from an accepting run (`acceptsIn_of_tableau_sat`), and the equivalence `tableau_sat_iff` (`planning/succinct-cook-levin.md`, S1). * The successor part of a locally consistent window is a function of its time-`t` part (`post_of_pre`): two locally consistent local configurations with the same cells, heads and state at time `t`, one of them with at most one head per tape, agree on the cell and head at time `t + 1` of every tape whose head is far, and on everything when every head is in the window. * The…
--
--   **A row encoding `c` is followed by a row encoding `M.step c`**, when every window is
--   locally consistent; the emission bits of the step are those of `c`.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.TM
--   open MIPRE.TM.CookLevin
--   open Turing MIPRE.SAT MultiInputTM
--   variable {i w : ℕ} {Symbol State : Type*} [Fintype Symbol] [DecidableEq Symbol] [Fintype State]
--
--   theorem MIPRE.TM.CookLevin.rowOk_step (a : TabVar i w Symbol State S G → Bool) (t : Fin S)
--       (c : Cfg i w Symbol State input) (hrow : RowOk a t.castSucc c) (hin : HeadsIn c S)
--       (hin' : HeadsIn (M.step c) S)
--       (hwin : ∀ js, checkPred M acc (fun v => a (winVarOf (G := G) t js v)))
--       (hbdry : ∀ d (p : Pos S) v, p.IsBdry → a (.cell t.succ d p v) = decide (v = .bdry))
--       (hbdryh : ∀ d (p : Pos S), p.IsBdry → a (.head t.succ d p) = false) :
--       RowOk a t.succ (M.step c) ∧ a (.emitOne t) = decide (M.outputSymbol c = some acc) ∧
--         a (.emitBad t) = decide (M.outputSymbol c ≠ none ∧ M.outputSymbol c ≠ some acc)
--   ```
--
--   **Formalization Note** `MIPRE.TM.CookLevin.rowOk_step` is declared in `MIPRE/TM/CookLevin/Sound.lean`, lines 406–480. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/TM/CookLevin/Sound.lean#L406-L480

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Computability.Language
import Mathlib.Data.Finset.Max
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
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_0c.hex_e6.Def_MIPRE_Cslib_Foundations_Data_RelatesInSteps
import Definitions.hex_7d.hex_23.Def_MIPRE_Cslib_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_30.hex_06.Def_MIPRE_TM_MultiInput_Deterministic
import Definitions.hex_ea.hex_26.Def_MIPRE_TM_CookLevin_Local
import Definitions.hex_21.hex_e1.Def_MIPRE_Foundations_SAT_Tseitin
import Definitions.hex_24.hex_4a.Def_MIPRE_TM_CookLevin_Tableau
import Definitions.hex_ab.hex_fd.Def_MIPRE_TM_CookLevin_Semantics
import Definitions.hex_5d.hex_26.Def_MIPRE_TM_CookLevin_Correct
import Definitions.hex_21.hex_5e.Def_MIPRE_TM_CookLevin_Sound

open MIPRE
open MIPRE.TM
open MIPRE.TM.CookLevin
open Turing MIPRE.SAT MultiInputTM
variable {i w : ℕ} {Symbol State : Type*} [Fintype Symbol] [DecidableEq Symbol] [Fintype State]
  [DecidableEq State] {S G : ℕ}
  (M : MultiInputTM i w Symbol State) (acc : Symbol) {input : Fin i → List Symbol}
omit [Fintype Symbol] [Fintype State]

theorem MIPRE.TM.CookLevin.rowOk_step (a : TabVar i w Symbol State S G → Bool) (t : Fin S)
    (c : Cfg i w Symbol State input) (hrow : RowOk a t.castSucc c) (hin : HeadsIn c S)
    (hin' : HeadsIn (M.step c) S)
    (hwin : ∀ js, checkPred M acc (fun v => a (winVarOf (G := G) t js v)))
    (hbdry : ∀ d (p : Pos S) v, p.IsBdry → a (.cell t.succ d p v) = decide (v = .bdry))
    (hbdryh : ∀ d (p : Pos S), p.IsBdry → a (.head t.succ d p) = false) :
    RowOk a t.succ (M.step c) ∧ a (.emitOne t) = decide (M.outputSymbol c = some acc) ∧
      a (.emitBad t) = decide (M.outputSymbol c ≠ none ∧ M.outputSymbol c ≠ some acc) := by sorry
