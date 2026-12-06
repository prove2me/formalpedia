-- Prove2me | Theorems.hex_65.hex_f0.Thm_ssc_d1_driver_leaf_return
-- name    : ssc_d1_driver_leaf_return
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:03.012245+00:00
-- url     : https://prove2.me/theorems/65f0d1ce-9e8a-5de5-aa39-33e5623f2702
-- title:
--   Bounded leaf evaluation through the recursion stack
-- statement:
--   The leaf interpreter returns the canonical reduced contraction to its caller, with a bound on running time and polynomial space.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_bc.hex_fd.Def_SscLeafRequestTape
import Definitions.hex_79.hex_cb.Def_SscReachableLeaf

open Ssc Ssc.D1 Ssc.D1.ReachableLeaf Ssc.WordCode Ssc.WordCode.WordFunction Ssc.StackCode
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 8000
set_option maxHeartbeats 600000
attribute [local irreducible] LeafBridge.work DirectoryFrame.frame

theorem ssc_d1_driver_leaf_return {states} (M : Machine states) : ∃D,∀ {d k p C A b vdeg}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool)
    (mon : (wordPolynomial (R:=ℤ) w).Monic) (admiss : Admissible C vdeg I) (len : I.ell=k+1)
    (G : PortNetwork (integralTower (wordPolynomial w) (k+1)))
    (refs : Fin G.left ⊕ Fin G.right→VertexRecord I.left I.right d k),
    (∀i,(refs i).ValidAt (GraphRows.root k I entry w mon).arity I.s (I.prec+64*I.edges*I.s) (G.arity i)) →
    (∀i bits,(refs i).value mon (fun v=>RingCode.bitVector (p:=v) w) (GraphRows.root k I entry w mon) bits=G.entryOf i bits) →
    ∀(threshold points : ℕ) (trail tag : List Bool) (B : ℕ),
    let ctx : NodeStore.Parameters := ⟨List.ofFn w,k+1,I.s,threshold,points,I.prec,NativeStack.bodyBits (encode I)⟩
    let params := packed ctx.fields
    let dir := BirthDirectory.directory G refs
    let raw := LeafRequestTape.request dir (p+1) trail
    let value := (TapeCodec.block d k (p+1)).write (RingCode.encodeTower d k mon (p+1)
      (towerTransfer (residueHom (p+1)) (wordPolynomial w) (k+1) G.value))
    2≤B → (I.s+(encode I).length+2)^b≤B → params.length≤B → raw.length≤B → tag.length≤B →
    ∃t≤B^D*2^(vertexWidth C A I.s+G.edges),(LeafBridge.machine M).Returns (B^D)
      (ListRegisterProgram.wordStore (LeafBridge.bank params raw tag)) t
      (ListRegisterProgram.wordStore (LeafBridge.bank params (ReturnStack.state 2 value trail) [false])) := by sorry
