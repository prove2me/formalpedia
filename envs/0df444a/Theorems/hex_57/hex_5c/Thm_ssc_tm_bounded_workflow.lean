-- Prove2me | Theorems.hex_57.hex_5c.Thm_ssc_tm_bounded_workflow
-- name    : ssc_tm_bounded_workflow
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:54.528111+00:00
-- url     : https://prove2.me/theorems/575c0999-bfbe-5d84-92b5-3cf65d630c5c
-- title:
--   Single-tape execution with separate space and time bounds
-- statement:
--   A finite routine using polynomial space and a polynomial number of instructions times an exponential visit factor compiles to a fixed four-symbol TM with the same factor only in its time bound.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_85.hex_19.Def_SscWorkflowBracket

open Ssc Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

theorem ssc_tm_bounded_workflow {k} (r : Routine ((k+1)+3)) (d : ℕ) :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),∀ (word : List Symbol) (N W u : ℕ) (out : Store (k+1)),
      2≤N → word.length≤N → Symbol.blank∉word → u≤N^d*2^W →
      r.Returns (N^d) (ListRegisterProgram.wordStore (initialBanks k word)) u (ListRegisterProgram.wordStore out) →
      ∃ t≤N^D*2^W,HaltsUsing M word (fun bits=>bits=out 0) t (N^D) := by sorry
