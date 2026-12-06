-- Prove2me | Theorems.hex_84.hex_ad.Thm_ssc_tm_assignment_fold
-- name    : ssc_tm_assignment_fold
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:31.883051+00:00
-- url     : https://prove2.me/theorems/84ad3a23-fed7-5789-8696-fce5c82c0d90
-- title:
--   One-tape enumeration with a polynomial callback
-- statement:
--   A single TM initializes its registers, processes each binary assignment in order with the supplied polynomial callback and returns the result. Its space bound is independent of the number of assignments.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_b7.hex_78.Def_SscWordVisit
import Definitions.hex_91.hex_29.Def_SscVisitMachine

open Ssc Ssc.StackCode Ssc.StackCode.Workflow Ssc.WordCode Ssc.WordCode.Resources
open OAI.Algorithms.SubexponentialSAT

theorem ssc_tm_assignment_fold {k : ℕ} (e : WordVisit.Slots (k+1)) (init body finish : Block (k+1))
    (initPoly : Poly init) (bodyPoly : Poly body) (finishPoly : Poly finish)
    (bounded : Stable body) (keep : ∀ s,body.proc.result s (e 0)=s (e 0)) :
    ∃ (q : ℕ) (M : Machine q) (d : ℕ), ∀ (w : List Symbol) (B width : ℕ),
      let s := initialBanks k w
      let a := init.proc.result s
      let visit := WordVisit.round e body
      let out := WordVisit.states visit a (2^width)
      let H := B^d
      let peak := (k+4)*(B+1)+H+1
      Symbol.blank∉w → 2≤B → Fits s B → Fits a B →
      (a (e 0)).length=width → bitsValue (a (e 0))=0 →
      ∃ t≤3*w.length*(w.length+1)+8*w.length+3*(k+3)+8+
        8*(peak+1)*((H+2)*(2^width+2)),
        HaltsUsing M w (fun bits=>bits=finish.proc.result out 0) t (2*w.length+peak+3) := by sorry
