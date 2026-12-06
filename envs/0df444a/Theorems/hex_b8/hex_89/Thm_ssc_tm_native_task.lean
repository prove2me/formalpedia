-- Prove2me | Theorems.hex_b8.hex_89.Thm_ssc_tm_native_task
-- name    : ssc_tm_native_task
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:48.715549+00:00
-- url     : https://prove2.me/theorems/b88917aa-e613-55b6-a3c6-ffb381502f16
-- title:
--   A native machine as a callable word program
-- statement:
--   Use a given four-symbol single-tape computation inside the word program with polynomial space and the original exponential transition factor.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, machine simulation

import Definitions.hex_6d.hex_9d.Def_SscNativeTask
open Ssc Ssc.D1 Ssc.TapeTask Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode
open OAI.Algorithms.SubexponentialSAT

theorem ssc_tm_native_task {q : ℕ} (M : Machine q) (d : ℕ) : ∃e,∀ {B fee t S : ℕ}
    (ctx : List Bool) (w : List Symbol) (pred : List Bool→Prop),2≤B → 0<fee →
    ctx.length≤B → (NativeStack.bodyBits w).length≤B → HaltsUsing M w pred t S → t≤B^d*fee → S≤B^d →
    ∃a,pred a ∧ Executes (NativeTask.program M) e B fee (threeWords ctx (NativeStack.bodyBits w) []) (threeWords ctx a []) := by sorry
