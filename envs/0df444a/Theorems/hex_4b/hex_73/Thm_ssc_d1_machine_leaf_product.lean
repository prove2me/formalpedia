-- Prove2me | Theorems.hex_4b.hex_73.Thm_ssc_d1_machine_leaf_product
-- name    : ssc_d1_machine_leaf_product
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:14.964772+00:00
-- url     : https://prove2.me/theorems/4b73e4dc-a31e-5410-a967-f6d6bb1b5968
-- title:
--   Product over an encoded vertex stream
-- statement:
--   The vertex scan multiplies every evaluated factor, preserves the remaining stream and uses polynomial space.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_eb.hex_04.Def_SscLeafLedger

open Ssc Ssc.D1 Ssc.D1.LeafProduct Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

theorem ssc_d1_machine_leaf_product {states} (M : Machine states) : ∃ D : ℕ,∀ {n d k q A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (rows : List (Row n I.left I.right d k)) (x : Fin n→Bool) (tail : List Bool) (init : SampleBlock d k q) (E : ℕ)
    (s : Store LeafProduct.Size) (B : ℕ),
    let low := RingCode.bitVector (p:=q) w
    let ops := RingCode.tower (t:=k) q low
    let c := TapeCodec.block d k q
    let params := CoefficientMachine.parameters d k q low
    let f := fun z row=>ops.mul z (factor I entry w mon q x row)
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B →
    2≤B → Fits s B → VertexCall.InputWords I w x k q (s ∘ vertex) →
    (∀r∈rows,VertexCall.WellFormed I r.1.length r.2 ∧ VertexCall.exponent W r.2≤E) →
    s (data 0)=tape rows tail → (s counter).length=rows.length → Config params s → s (reg 0)=c.write init →
    ∃ (t : ℕ) (out : Store LeafProduct.Size), t≤(B^D*2^E+3)*rows.length+2 ∧
      (LeafProduct.program M).Returns (max (B^D) ((LeafProduct.Size+3)*(B+1)+1))
        (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      Fits out B ∧ Preserves s out ∧ Config params out ∧ out counter=[] ∧ out (data 0)=tail ∧ out (reg 0)=c.write (rows.foldl f init) := by sorry
