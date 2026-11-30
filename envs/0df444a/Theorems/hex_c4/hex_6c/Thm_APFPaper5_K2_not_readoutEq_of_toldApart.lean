-- Prove2me | Theorems.hex_c4.hex_6c.Thm_APFPaper5_K2_not_readoutEq_of_toldApart
-- name    : APFPaper5.K2.not_readoutEq_of_toldApart
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T15:34:53.57721+00:00
-- url     : https://prove2.me/theorems/c46c755e-039b-4aba-a098-9d038549676a
-- title:
--   not readoutEq of toldApart
-- statement:
--   Result: not readoutEq of toldApart. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem not_readoutEq_of_toldApart (Defd : (g : Context) → Raw g → WordFrom Frag g → Prop)
--       (value : (g : Context) → WordFrom Frag g → Raw g → Val)
--       {a b : Context} (W W' : Word Frag a b) (h : ToldApart Defd value W W') :
--       ¬ ReadoutEq Defd value W W'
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
--   ['Theorems.Thm_APFPaper5_K2_closed_boundary_on_words:218; pullbacks v39; source SHA-256 53befb18d62f4f7ca23091d8275015586b7d38d3cc263a68544f0abab264b9e5']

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

theorem APFPaper5.K2.not_readoutEq_of_toldApart (Defd : (g : Context) → Raw g → WordFrom Frag g → Prop)
    (value : (g : Context) → WordFrom Frag g → Raw g → Val)
    {a b : Context} (W W' : Word Frag a b) (h : ToldApart Defd value W W') :
    ¬ ReadoutEq Defd value W W' := by sorry
