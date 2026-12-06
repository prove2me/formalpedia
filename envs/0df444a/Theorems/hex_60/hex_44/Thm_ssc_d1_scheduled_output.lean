-- Prove2me | Theorems.hex_60.hex_44.Thm_ssc_d1_scheduled_output
-- name    : ssc_d1_scheduled_output
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:14.17112+00:00
-- url     : https://prove2.me/theorems/60442689-0008-5c04-8fdd-b79acacbbadf
-- title:
--   The quantitative recursion outputs every coefficient for admissible D.1 inputs
-- statement:
--   A single binary extension of explicitly bounded size suffices at the root and every descendant. The scheduled recursion returns all requested bits and branches on every nonleaf with the degree and edge shrinkage required by the quantitative argument.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, end-to-end mathematical correctness. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_38.hex_bb.Def_SscTreeCalls

theorem ssc_d1_scheduled_output (C b : ℕ) (hC : 0<C) :
    ∃ s₀ : ℕ, ∀ (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I), s₀≤I.s → Ssc.D1.Admissible C b I →
      ∃ (f : Polynomial ℤ) (mon : f.Monic), f.natDegree=Ssc.D1.extensionDegree C I.s ∧
        Irreducible (f.map (Int.castRingHom (ZMod 2))) ∧ (∀ i, f.coeff i=0 ∨ f.coeff i=1) ∧
        2^f.natDegree<2*(2*(C*I.s)*(I.s+1)+1) ∧ Ssc.D1.treeOutput I entry mon=Ssc.D1.record I (Ssc.D1.value I entry) ∧
        ∀ d G p, Ssc.D1.TreeCall mon I entry d G p →
          G.Valid (Ssc.D1.degreeLimit I.s) ∧ G.edges*8^d≤C*I.s ∧ 0<p ∧ G.left+G.right≤I.left+I.right+3*(C*I.s)*d ∧
          (G.edges≤Ssc.D1.leafThreshold I.s (Nat.clog 2 I.s) → Ssc.D1.choosePlacement I.s d G=none) ∧
          (Ssc.D1.leafThreshold I.s (Nat.clog 2 I.s)<G.edges →
            ∃ P : Ssc.D1.CallPlacement G, Ssc.D1.choosePlacement I.s d G=some P ∧ P.Quantitative I.s d ∧ G.edges*(2*2^P.a-1)<2^f.natDegree) := by sorry
