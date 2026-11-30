-- Prove2me | Theorems.hex_52.hex_8d.Thm_SmaleNinth_ordinary_matrix_pair_input
-- name    : SmaleNinth.ordinary_matrix_pair_input
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:57:47.011697+00:00
-- url     : https://prove2.me/theorems/528d825a-1294-56ba-a96f-b6f2588ab270
-- title:
--   Prepare complementary-basis input from an ordinary real matrix tape
-- statement:
--   One fragment copies an ordinary dense matrix tape to protected caller memory and writes the disjoint source, basis and scratch headers for the complementary-basis routine. It works for every ordered field within a fixed dimension-polynomial clock.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderLayout.lean

import Definitions.hex_6a.hex_d9.Def_OAILP_Recovery_PairBuilderLayout
import Definitions.hex_6a.hex_c1.Def_OAILP_RAM_CallableScopedAccess
import Definitions.hex_87.hex_f5.Def_OAILP_RAM_CallableOddBase
import Definitions.hex_66.hex_45.Def_OAILP_Geometry_GramEncoding
import Definitions.hex_ac.hex_b1.Def_OAILP_Geometry_UniformTable
import Mathlib.Algebra.Polynomial.Eval.Defs

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry OAI.Optimization.LinearProgramming.Recovery

theorem SmaleNinth.ordinary_matrix_pair_input {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (f : Fragment) (clock : Polynomial ℕ), f.FixedAccess ∧
      ∀ (h n : ℕ) (M : Matrix (Fin h) (Fin n) K) (native : Memory K),
      ∃ (t : Memory K) (layout : PairBuilder.Layout h n),
        f.Run (fun _ : K => True) (Odd.memory native (start [h,n] (encodedGramInput M)).memory)
          (clock.eval (h+n)) (Odd.memory native t) ∧
        PairBuilder.InputRegs layout t ∧ uniformRect h n layout.src t = M ∧ layout.previous = 0 ∧
        layout.src = 256+h*n ∧ layout.out = 256+h*n+h*n ∧ layout.scratch = 256+h*n+h*n+n*n := by sorry
