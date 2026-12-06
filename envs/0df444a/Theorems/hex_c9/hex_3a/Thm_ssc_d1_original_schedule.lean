-- Prove2me | Theorems.hex_c9.hex_3a.Thm_ssc_d1_original_schedule
-- name    : ssc_d1_original_schedule
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:52.793952+00:00
-- url     : https://prove2.me/theorems/c93afc81-866f-59d4-96bd-17f2630d7953
-- title:
--   Original-input correctness and bounds on every call of the computed schedule
-- statement:
--   The selected modulus and computed greedy schedule produce the original contraction word. At each reachable node the known numerical invariants hold and the code takes a leaf exactly at the threshold on sufficiently large admissible inputs.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, recursive output and schedule. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c4.hex_7e.Def_SscFiniteCalls

theorem ssc_d1_original_schedule (C b : ℕ) (hC : 0<C) : ∃ s₀ : ℕ, ∀ (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I),
    s₀≤I.s → Ssc.D1.Admissible C b I →
    Ssc.D1.runContraction C I entry=Ssc.D1.record I (Ssc.D1.value I entry) ∧
      ∃ (d k : ℕ) (w : Fin (d+1) → Bool) (mon : (Ssc.D1.wordPolynomial (R:=ℤ) w).Monic) (len : I.ell=k+1),
      Ssc.D1.selectModulus (d+1)=some w ∧ d+1=Ssc.D1.extensionDegree C I.s ∧
      let root : Ssc.D1.PortNetwork (Ssc.D1.integralTower (Ssc.D1.wordPolynomial (R:=ℤ) w) (k+1)) := len ▸ Ssc.D1.rootNetwork I entry mon
      ∀ depth G p, Ssc.D1.FiniteCall mon d k I.s (fun v => Ssc.D1.RingCode.bitVector (p:=v) w) root I.prec depth G p →
        G.Valid (Ssc.D1.degreeLimit I.s) ∧ G.edges*8^depth≤C*I.s ∧ 0<p ∧
        G.left+G.right≤I.left+I.right+3*(C*I.s)*depth ∧
        (G.edges≤Ssc.D1.leafThreshold I.s (Nat.clog 2 I.s) → Ssc.D1.greedySchedule I.s depth G=none) ∧
        (Ssc.D1.leafThreshold I.s (Nat.clog 2 I.s)<G.edges → ∃ P : Ssc.D1.CallPlacement G,
          Ssc.D1.greedySchedule I.s depth G=some P ∧ P.Quantitative I.s depth ∧ G.edges*(2*2^P.a-1)<2^(d+1)) := by sorry
