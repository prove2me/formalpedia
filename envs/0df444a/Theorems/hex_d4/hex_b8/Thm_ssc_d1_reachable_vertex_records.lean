-- Prove2me | Theorems.hex_d4.hex_b8.Thm_ssc_d1_reachable_vertex_records
-- name    : ssc_d1_reachable_vertex_records
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:10.671664+00:00
-- url     : https://prove2.me/theorems/d4b86c1b-d23c-57a7-9450-b3f45f7c8d50
-- title:
--   Immutable finite records for every vertex of every actual call
-- statement:
--   At every depth, each remaining vertex is represented by one bounded-size record. On every possible port word it denotes exactly the integral vertex function in that call, including retained packets from earlier calls.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, retained and created vertex entries. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords

theorem ssc_d1_reachable_vertex_records {f : Polynomial ℤ} (mon : f.Monic) (d k s : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (j : Fin (d+1)), (low v).get j=(f.coeff j.val : ZMod (2^v)))
    (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (prec : ℕ)
    {depth G p} (call : Ssc.D1.FiniteCall mon d k s low root prec depth G p) :
    ∀ i : Fin G.left ⊕ Fin G.right, ∃ z : Ssc.D1.VertexRecord root.left root.right d k,
      z.write.length≤Ssc.D1.VertexRecord.bitBudget s root.edges prec d k (root.left+root.right) ∧
      ∀ args, z.value mon low root args=G.entryOf i args := by sorry
