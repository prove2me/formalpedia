-- Prove2me | Theorems.hex_bc.hex_fc.Thm_ssc_d1_group_packet_entries
-- name    : ssc_d1_group_packet_entries
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:00.40478+00:00
-- url     : https://prove2.me/theorems/bcfcc026-0645-520a-a7ff-b9b0f48e60d0
-- title:
--   Group value as a product of explicit packet entries
-- statement:
--   Expanding the weighted child value over the numbered child edge bits yields the retained entry times the product of the packet coefficients and source powers. The packet coefficients are computed by finite recursion on the affine rows.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, the child networks. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_72.hex_8b.Def_SscPacketEvaluation

theorem ssc_d1_group_packet_entries {K R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (retained : ∀ g, Fin (Ssc.D1.localSize L.rowSide L.colSide g) → R)
    (supported : ∀ e t, (L.place e).1≠t.1 → ∀ b, Q e t b=0)
    (β : Ssc.D1.ModeCode (L.counts p) p) (g : Fin r) :
    let P := Ssc.D1.groupedRows (fun t => (Ssc.D1.portsIn L.rowSide t).card) retained
      (Ssc.D1.groupedRead L.rowSide L.colSide) (L.localTerm W) (L.coefficients (p:=p) Q)
    Ssc.D1.codedChild P (L.sources p) β g = ∑ x : Fin (L.edgeCount g) → Bool,
      retained g (L.childBits g x) * ∏ k : K, L.packetScalar W Q g β k (L.childBits g x) := by sorry
