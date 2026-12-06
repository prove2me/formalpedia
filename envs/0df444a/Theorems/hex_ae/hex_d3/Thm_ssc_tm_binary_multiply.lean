-- Prove2me | Theorems.hex_ae.hex_d3.Thm_ssc_tm_binary_multiply
-- name    : ssc_tm_binary_multiply
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:44.779935+00:00
-- url     : https://prove2.me/theorems/aed3a90e-6004-5da8-acb3-dd44ccf2c263
-- title:
--   Uniform quadratic-time multiplication modulo a power of two on a single tape
-- statement:
--   The shift-and-add TM multiplies two n-bit words and adds their product to an n-bit accumulator modulo two to the power n. It runs in at most (n+1)(9n+4) transitions on 3n+2 cells, including both boundary separators.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Appendix D, polynomial-time binary arithmetic

import Definitions.hex_c5.hex_61.Def_SscProduct
import Mathlib.Data.Nat.Log

theorem ssc_tm_binary_multiply (rows : List Ssc.ProductRow) (L suffix : List Ssc.Symbol) (base : ℤ) :
    let n := rows.length
    let last := Nat.log 2 (Ssc.productY rows)
    let time := (last+1)*(9*n+3)+last
    ∃ (out : List Ssc.ProductRow) (lastBit : Bool),
      let finish := Ssc.productCfg 7 lastBit false false L (.sep::Ssc.productWord out++ .sep::suffix) base
      Ssc.Segment Ssc.multiplyMachine base (base+3*(n:ℤ)+1)
        (Ssc.productCfg 0 false false false L (.sep::Ssc.productWord rows++ .sep::suffix) base) time finish ∧
      Turing.TM0.step Ssc.multiplyMachine finish.1=none ∧ out.length=n ∧ Ssc.productY out=0 ∧
      Ssc.productA out=(Ssc.productA rows+Ssc.productX rows*Ssc.productY rows)%(2^n) ∧ time≤(n+1)*(9*n+4) := by sorry
