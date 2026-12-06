-- Prove2me | Theorems.hex_5f.hex_8a.Thm_ssc_d1_lifted_child
-- name    : ssc_d1_lifted_child
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:22.184208+00:00
-- url     : https://prove2.me/theorems/5f8a6028-87f8-5565-b5e6-fdf17aab6227
-- title:
--   Each child is a valid input for the recursive network operation
-- statement:
--   A numbered child with unchanged retained functions and frozen packet functions has the required contraction at its creation precision. Both ordered port lists are valid, degrees are bounded, and the number of new vertices is bounded by the packet count.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, graph and precision invariants. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_08.hex_9d.Def_SscRecursiveNetwork

theorem ssc_d1_lifted_child {K A R : Type} [Fintype K] [DecidableEq K] [CommRing A] [CommRing R] {a r p : ℕ}
    (G : Ssc.D1.PortNetwork A) (L : Ssc.D1.TileLayout K G.edges a r) (inj : Function.Injective L.place)
    (reduce : A →+* R) (freeze : R → A) (roundTrip : Function.RightInverse freeze reduce)
    (W : Fin G.edges → Fin G.edges → R) (Q : Fin G.edges → L.Addresses → ℕ → R)
    (lv : Fin G.left → Fin r) (rv : Fin G.right → Fin r)
    (lr : ∀ v, ∀ e∈G.leftPort v, L.rowSide e=lv v) (rr : ∀ v, ∀ e∈G.rightPort v, L.colSide e=rv v)
    (g : Fin r) (β : Ssc.D1.ModeCode (L.counts p) p) (Δ : ℕ) (valid : G.Valid Δ) (packetDegree : 2*2^a≤Δ) :
    let H := Ssc.D1.TileLayout.liftedChild G L freeze W Q lv rv lr rr g β
    H.Valid Δ ∧ H.edges=L.edgeCount g ∧ H.left+H.right≤G.left+G.right+Fintype.card K ∧
    reduce H.value=L.childContraction W Q lv rv G.leftPort G.rightPort lr rr
      (Ssc.D1.reduceEntry reduce G.leftEntry) (Ssc.D1.reduceEntry reduce G.rightEntry) g β := by sorry
