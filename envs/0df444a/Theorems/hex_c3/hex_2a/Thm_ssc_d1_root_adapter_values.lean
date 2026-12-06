-- Prove2me | Theorems.hex_c3.hex_2a.Thm_ssc_d1_root_adapter_values
-- name    : ssc_d1_root_adapter_values
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:11.47063+00:00
-- url     : https://prove2.me/theorems/c32a2bc3-7654-534c-9250-bf2b1f8457cc
-- title:
--   Input and output of the root program
-- statement:
--   For the modulus selected on the real input, the terminal projection returns precisely the requested base coefficients.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_84.hex_eb.Def_SscBranchSelection
import Definitions.hex_90.hex_ec.Def_SscNodeMoves
import Definitions.hex_7c.hex_86.Def_SscRootAdapters
open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction
set_option maxRecDepth 7000
set_option maxHeartbeats 600000

theorem ssc_d1_root_adapter_values (C deg switch : ℕ) (density : 0<C) (I : Input) (entry : Entry I) (h : Admissible C deg I) :
    ∃(d k : ℕ) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic),
    let f := wordPolynomial (R:=ℤ) w
    let G := VisitGraph.original I entry w mon k
    let raw := (encode I).flatMap symbolBits
    let ctx := VisitGraph.ctx k (RootControl.threshold switch I.s I.edges) (2^(d+1)) I w
    I.ell=k+1 ∧ d+1=extensionDegree C I.s ∧ f.natDegree=d+1 ∧ Irreducible (f.map (Int.castRingHom (ZMod 2))) ∧
      (∀p (j : Fin (d+1)),(RingCode.bitVector (p:=p) w).get j=(f.coeff j.val:ZMod (2^p))) ∧
      RootAdapters.context C switch raw=packed ctx.fields ∧
      RootAdapters.boot raw=NodeMoves.state (NodeFrame.initial (BranchSelection.node G 0 I.prec)) [] ∧
      RootControl.output (packed ctx.fields) (ReturnStack.state 3 (VisitGraph.answer G I.prec) [])=record I (value I entry) := by sorry
