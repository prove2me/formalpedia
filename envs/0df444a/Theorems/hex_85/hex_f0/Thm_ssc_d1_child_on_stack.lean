-- Prove2me | Theorems.hex_85.hex_f0.Thm_ssc_d1_child_on_stack
-- name    : ssc_d1_child_on_stack
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:02.251589+00:00
-- url     : https://prove2.me/theorems/85f03b8c-669a-5ffb-86c0-8b4eee8a847f
-- title:
--   The actual child call and its return word
-- statement:
--   Identify the child frame, verify its size decrease and prove that its answer is the factor used by the parent.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_24.hex_95.Def_SscBranchWords
open Ssc Ssc.D1 Ssc.D1.VisitGeometry
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

theorem ssc_d1_child_on_stack {I : Input} {entry : Entry I} {d k cutoff Δ} {w : Fin (d+1)→Bool}
    {mon : (wordPolynomial (R:=ℤ) w).Monic} (V : Placed I entry w mon k cutoff Δ)
    (dim : (wordPolynomial (R:=ℤ) w).natDegree=d+1)
    (coef : ∀p (i : Fin (d+1)),(RingCode.bitVector (p:=p) w).get i=((wordPolynomial (R:=ℤ) w).coeff i.val:ZMod (2^p)))
    (sound : TowerFunction.Sound) (odd : PacketWeights.Integral V.P.a) (hp : 0<V.precision)
    (edges : V.doc.graph.edges≤I.edges) (t : Grid V.P.a) (h : activeShift V.P.u t) (z : Fin (d+1)→Bool)
    (xs : List ℕ) (g : Fin 64) (bits : V.exponent t≤I.prec+64*I.edges*I.s) :
    let ctx := VisitGraph.ctx k cutoff (2^(d+1)) I w
    xs∈PointFold.choices ctx V.N t.val →
    ∃H : VisitGraph.Description I entry w mon k,
      NodeFrame.child ctx V.N t.val (WordOrder.rank z) g.val (ModeCursorTape.nums xs)=BranchSelection.node H (V.depth+1) (V.exponent t) ∧
      VisitGraph.answer H (V.exponent t)=V.childWord t h z xs g ∧ H.graph.Valid Δ ∧ 8*H.graph.edges≤V.doc.graph.edges ∧
      H.graph.left+H.graph.right≤V.doc.graph.left+V.doc.graph.right+3*V.doc.graph.edges := by sorry
