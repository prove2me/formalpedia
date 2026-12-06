-- Prove2me | Theorems.hex_d7.hex_1e.Thm_ssc_d1_machine_leaf_sum
-- name    : ssc_d1_machine_leaf_sum
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:16.936046+00:00
-- url     : https://prove2.me/theorems/d71ec95f-bd70-50ea-8b68-627cc1f163c8
-- title:
--   Execute the binary assignment scan
-- statement:
--   The physical counter visits all assignments, and the number of assignments multiplies time while the work space stays polynomial.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_67.hex_2e.Def_SscLeafContext

open Ssc Ssc.D1 Ssc.D1.LeafProduct Ssc.D1.LeafSumMachine Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

theorem ssc_d1_machine_leaf_sum {states} (M : Machine states) : ∃ D F : ℕ,∀ {n d k q A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (rows : List (Row n I.left I.right d k)) (tail : List Bool) (E : ℕ) (s : Store LeafProduct.Size) (B : ℕ),
    let c := TapeCodec.block d k q
    let ops := RingCode.tower (t:=k) q (RingCode.bitVector (p:=q) w)
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B →
    2≤B → Fits s B → Header I w q rows tail s →
    (∀r∈rows,VertexCall.WellFormed I r.1.length r.2 ∧ VertexCall.exponent W r.2≤E) →
    s (reg 4)=c.write ops.zero → s (extra 3)=List.replicate n false →
    ∃ (t : ℕ) (out : Store LeafProduct.Size), t≤(B^D*2^E+B^F+3)*2^n ∧
      (LeafSumMachine.routine M).Returns (max (B^D) ((LeafProduct.Size+3)*(B+1)+B^F+1))
        (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      Fits out B ∧ Header I w q rows tail out ∧ out (data 0)=tail ∧ out (reg 4)=c.write (prefixSum I entry w mon q rows (2^n)) := by sorry
