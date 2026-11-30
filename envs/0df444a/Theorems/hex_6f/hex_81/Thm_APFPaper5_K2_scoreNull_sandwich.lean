-- Prove2me | Theorems.hex_6f.hex_81.Thm_APFPaper5_K2_scoreNull_sandwich
-- name    : APFPaper5.K2.scoreNull_sandwich
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T15:41:16.874604+00:00
-- url     : https://prove2.me/theorems/6f81362b-73e0-452e-8a9a-38c6e250d6dc
-- title:
--   scoreNull sandwich
-- statement:
--   Result: scoreNull sandwich. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem scoreNull_sandwich {ι : Type uI} [Fintype ι]
--       (score : (g : Context) → WordFrom Frag g → Raw g → ℝ)
--       {a' a b b' : Context} (coef : ι → ℝ) (w : ι → Word Frag a b)
--       (L : Word Frag a' a) (R : Word Frag b b') (h : ScoreNull score coef w) :
--       ScoreNull score coef (fun i => L.append ((w i).append R))
--   ```
--
--   Module context and limits: Theorems concern supplied admission, value and score data; ZeroConvention is retained where used. Point separation is built into ReadoutEq and does not prove separation of linear combinations, physical readout coverage, a finite-dimensional algebra or an adjoint.
--
--   Source scope parameters:
--
--   ```lean
--   universe uC uF uX uV uR uI
--   variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}
--     {Val : Type uV}
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K2_closed_boundary_on_words:266; pullbacks v39; source SHA-256 53befb18d62f4f7ca23091d8275015586b7d38d3cc263a68544f0abab264b9e5']

import Definitions.hex_4c.hex_f2.Def_APFPaper5_K2_closed_boundary_on_words_Vocabulary
import Definitions.hex_e1.hex_94.Def_APFPaper5_K2_ClosedBoundary
import Theorems.hex_a7.hex_6f.Thm_APFPaper1_Continuation_contextEq_sandwich
import Theorems.hex_6b.hex_08.Thm_APFPaper1_Continuation_contextEq_sandwich_all
import Theorems.hex_09.hex_3f.Thm_APFPaper1_Continuation_contextEq_all_of_ambientHeredity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper5.K2
end APFPaper5.K2
open APFPaper5
open APFPaper5.K2
universe uC uF uX uV uR uI
variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}
  {Val : Type uV}

/-! ### The classes multiply -/



















/-! ### The word admitted nowhere is the zero -/













/-! ### Words that differ are told apart by a completed word -/











/-! ### The combinations no score can see -/

theorem APFPaper5.K2.scoreNull_sandwich {ι : Type uI} [Fintype ι]
    (score : (g : Context) → WordFrom Frag g → Raw g → ℝ)
    {a' a b b' : Context} (coef : ι → ℝ) (w : ι → Word Frag a b)
    (L : Word Frag a' a) (R : Word Frag b b') (h : ScoreNull score coef w) :
    ScoreNull score coef (fun i => L.append ((w i).append R)) := by sorry
