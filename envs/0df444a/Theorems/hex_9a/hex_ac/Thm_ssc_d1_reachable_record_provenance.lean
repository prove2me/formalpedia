-- Prove2me | Theorems.hex_9a.hex_ac.Thm_ssc_d1_reachable_record_provenance
-- name    : ssc_d1_reachable_record_provenance
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:22.839522+00:00
-- url     : https://prove2.me/theorems/9aac33c1-1dab-5c2e-a7cb-f15562a9fd56
-- title:
--   Provenance of the encoded vertices
-- statement:
--   One and the same record has bounded length, correct port arity or packet parameters, and the required entry function for every reachable vertex.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_30.hex_40.Def_SscRecordArity

theorem ssc_d1_reachable_record_provenance {f : Polynomial ℤ} (mon : f.Monic) (d k s : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (j : Fin (d+1)), (low v).get j=(f.coeff j.val : ZMod (2^v)))
    (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (prec : ℕ)
    {depth G p} (call : Ssc.D1.FiniteCall mon d k s low root prec depth G p) :
    ∀ i : Fin G.left ⊕ Fin G.right, ∃ z : Ssc.D1.VertexRecord root.left root.right d k,
      z.write.length≤Ssc.D1.VertexRecord.bitBudget s root.edges prec d k (root.left+root.right) ∧
      z.ValidAt root.arity s (prec+64*root.edges*s) (G.arity i) ∧ ∀ args, z.value mon low root args=G.entryOf i args := by sorry
