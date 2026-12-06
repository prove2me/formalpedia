-- Prove2me | Theorems.hex_9e.hex_65.Thm_ssc_tm_workflow_native
-- name    : ssc_tm_workflow_native
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:36.052586+00:00
-- url     : https://prove2.me/theorems/9e65c3c4-e334-5a13-bf8f-ef0bfa37120d
-- title:
--   Calling a native TM from a linked register program
-- statement:
--   A simulated native TM preserves the caller's registers and overwrites its query register with the answer. Its space and runtime enter the bounds separately.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_1f.hex_a4.Def_SscWorkflowRoutines

open Ssc Ssc.WordCode Ssc.StackCode Ssc.StackCode.Workflow OAI.Algorithms.SubexponentialSAT

theorem ssc_tm_workflow_native {v q B t S : ℕ} (ports : NativeStack.Ports v) (M : Machine q)
    (s : Store v) (input : List Symbol) (test : List Bool→Prop)
    (left : s ports.left=[]) (right : s ports.right=NativeStack.bodyBits input)
    (path : HaltsUsing M input test t S) (room : (pack (ListRegisterProgram.wordStore s)).length+8*S+10≤B) :
    ∃ bits, test bits ∧ ∃ u≤4*t+7*S+10,
      (native ports M).Returns B (ListRegisterProgram.wordStore s) u
        (ListRegisterProgram.wordStore (Function.update s ports.right bits)) := by sorry
