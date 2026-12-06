-- Prove2me | Theorems.hex_8c.hex_d5.Thm_ssc_tm_polynomial_routine
-- name    : ssc_tm_polynomial_routine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:16.025034+00:00
-- url     : https://prove2.me/theorems/8cd58b75-bc8b-5209-83a9-8aeff65481e9
-- title:
--   Polynomial word procedures on a single tape
-- statement:
--   One fixed TM implements any verified polynomial-time word procedure with a common polynomial bound on its time and tape space.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_77.hex_aa.Def_SscWordResourceBounds

open Ssc Ssc.StackCode Ssc.WordCode Ssc.WordCode.Resources

theorem ssc_tm_polynomial_routine {k : ℕ} (p : Proc (k+1)) (poly : PolyProc p) :
    ∃ (q : ℕ) (M : Machine q) (d : ℕ), 0<d ∧
      ∀ (n : ℕ) (w : List Symbol), 2≤n → w.length≤3*n+2 → Symbol.blank∉w →
      ∃ t≤n^d, HaltsUsing M w (fun out => out=p.result (initialBanks k w) 0) t (n^d) := by sorry
