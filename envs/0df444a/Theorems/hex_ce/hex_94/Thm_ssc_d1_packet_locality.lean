-- Prove2me | Theorems.hex_ce.hex_94.Thm_ssc_d1_packet_locality
-- name    : ssc_d1_packet_locality
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:00.195476+00:00
-- url     : https://prove2.me/theorems/ce94d8a8-e92d-5ed1-82c0-b019a58deb0b
-- title:
--   A packet tensor depends only on its own ordered ports
-- statement:
--   Replacing all bits outside one packet by zero leaves that packet's rows and weighted source moments unchanged. Its entry can thus be evaluated from its own ordered port bits for every exponent tuple.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, the child networks. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_72.hex_8b.Def_SscPacketEvaluation

theorem ssc_d1_packet_locality {K R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (zero : ∀ e j, (L.place e).1≠(L.place j).1 → W e j=0)
    (β : Ssc.D1.ModeCode (L.counts p) p) (g : Fin r) (k : K) (x : Fin (L.edgeCount g) → Bool) :
    L.packetScalar W Q g β k (L.childBits g x)=L.packetScalar W Q g β k (L.packetCode g k ((L.packetPortList g k).map x)) := by sorry
