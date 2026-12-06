-- Prove2me | Theorems.hex_65.hex_c7.Thm_ssc_tm_native_stream_fold
-- name    : ssc_tm_native_stream_fold
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:44.077544+00:00
-- url     : https://prove2.me/theorems/65c7b2ca-1faf-5c55-b888-b63d0d5f8a58
-- title:
--   Stream a list of machine calls
-- statement:
--   The finite controller invokes the callback on every streamed record while reusing its space.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_d3.hex_6d.Def_SscNativeStream

open Ssc Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

theorem ssc_tm_native_stream_fold {v} (i : Fin v) (body : Routine (v+3)) {α : Type} (B S H : ℕ)
    (I : List α→Store v→Prop) (xs : List α) (s : Store v) (start : I xs s)
    (fits : ∀ ys t,I ys t → Fits t B) (count : ∀ ys t,I ys t → (t i).length=ys.length)
    (step : ∀ y ys t,I (y::ys) t → ∃ n u,n≤H ∧ body.Returns S (ListRegisterProgram.wordStore t) n (ListRegisterProgram.wordStore u) ∧ I ys u) :
    ∃ n u,n≤(H+3)*xs.length+2 ∧ (Stream.routine i body).Returns (max S ((v+3)*(B+1)+1))
      (ListRegisterProgram.wordStore s) n (ListRegisterProgram.wordStore u) ∧ I [] u := by sorry
