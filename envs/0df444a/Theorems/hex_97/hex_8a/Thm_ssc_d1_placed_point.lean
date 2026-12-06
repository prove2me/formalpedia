-- Prove2me | Theorems.hex_97.hex_8a.Thm_ssc_d1_placed_point
-- name    : ssc_d1_placed_point
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:31.157912+00:00
-- url     : https://prove2.me/theorems/978a269f-c7d0-551c-a234-861ac779e85a
-- title:
--   A bounded execution of one sample
-- statement:
--   The physical stack interpreter computes a numerical sample with bounds on the number of child calls and workspace.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Definitions.hex_fd.hex_94.Def_SscVisitBuffers
import Definitions.hex_59.hex_ce.Def_SscVisitCharges
open Ssc Ssc.D1 Ssc.D1.VisitGeometry Ssc.WordCode Ssc.WordCode.WordFunction Ssc.WordCode.WordRecords Ssc.D1.NodeMoves
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem ssc_d1_placed_point {I : Input} {entry : Entry I} {d k cutoff Δ} {w : Fin (d+1)→Bool}
    {mon : (wordPolynomial (R:=ℤ) w).Monic} (V : Placed I entry w mon k cutoff Δ)
    (dim : (wordPolynomial (R:=ℤ) w).natDegree=d+1)
    (coef : ∀p (i : Fin (d+1)),(RingCode.bitVector (p:=p) w).get i=((wordPolynomial (R:=ℤ) w).coeff i.val:ZMod (2^p)))
    (alu : BinaryMagnitude.Sound) (sound : TowerFunction.Sound) (odd : PacketWeights.Integral V.P.a)
    (hp : 0<V.precision) (edges : V.doc.graph.edges≤I.edges) (t : Grid V.P.a) (z : Fin (d+1)→Bool)
    (R B top hmax K : ℕ) (native : List Bool→List Bool→Prop) (trail : List Bool)
    (bits : V.exponent t≤I.prec+64*I.edges*I.s)
    (prior : FrameUsage.paid R V.depth trail) (height : V.depth≤top) (storage : FrameCapacity.room (GridSpace.capacity R) top≤B) :
    let ctx := VisitGraph.ctx k cutoff (2^(d+1)) I w
    let i := t.val
    let j := WordOrder.rank z
    let rs := GridTrace.rows ctx V.N V.raw i
    let ps := GridTrace.pairs ctx V.N V.raw i j
    GridSpace.Buffers ctx V.N V.raw R →
    (∀h : activeShift V.P.u t,
      SampleStream.value ctx.modulus (NodeFrame.v ctx V.N i) ctx.levels (NodeFrame.count ctx V.N i) (V.childWord t h z)=V.raw i j) →
    (¬activeShift V.P.u t→NodeFrame.zero ctx V.N i=V.raw i j) →
    (activeShift V.P.u t→NodeFrame.count ctx V.N i≤R ∧ prefixCount (PointFold.tiers ctx V.N i) (PointFold.budget ctx V.N i)≤hmax) →
    (∀H : VisitGraph.Description I entry w mon k,H.graph.Valid Δ → 8*H.graph.edges≤V.doc.graph.edges →
      H.graph.left+H.graph.right≤V.doc.graph.left+V.doc.graph.right+3*V.doc.graph.edges →
      ∀saved,FrameUsage.paid R (V.depth+1) saved →
      path alu ctx B native (state (NodeFrame.initial (BranchSelection.node H (V.depth+1) (V.exponent t))) saved)
        (returned ctx (VisitGraph.answer H (V.exponent t)) saved) K) →
    path alu ctx B native (state (NodeFrame.sample V.N i j rs ps) trail)
      (state (NodeFrame.sample V.N i (j+1) rs (GridTrace.pairs ctx V.N V.raw i (j+1))) trail) (VisitCharges.perPoint hmax K) := by sorry
