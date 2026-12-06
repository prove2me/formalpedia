-- Prove2me | Theorems.hex_bc.hex_55.Thm_ssc_tm_workflow
-- name    : ssc_tm_workflow
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:01.591688+00:00
-- url     : https://prove2.me/theorems/bc553404-a352-5f60-81cf-34970124ae62
-- title:
--   Time and space for linked stack routines
-- statement:
--   The compiled one-tape machine executes the fixed collection of stages, counting every transition and bounding tape space by the peak stack record.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_df.hex_f8.Def_SscStackWorkflow

open Ssc Ssc.StackCode Ssc.StackCode.Workflow

theorem ssc_tm_workflow {k : ℕ} {I : Type} [Fintype I] (parts : I→Routine (k+1))
    (route : I→Route (k+1) I) (start : I) :
    ∃ (q : ℕ) (M : Machine q), ∀ (w : List Symbol) (B T : ℕ) (out : Banks (k+1)),
      Symbol.blank∉w → Execution parts route B start (initialBanks k w) T out →
      ∃ t≤3*w.length*(w.length+1)+8*w.length+3*k+8+8*(B+1)*T,
        HaltsUsing M w (fun bits=>bits=out 0) t (2*w.length+B+3) := by sorry
