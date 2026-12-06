-- Prove2me | Theorems.hex_c5.hex_9b.Thm_ssc_d1_packet_stored_row
-- name    : ssc_d1_packet_stored_row
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:02.208836+00:00
-- url     : https://prove2.me/theorems/c59ba311-68c6-5126-a1c7-45857c80fb96
-- title:
--   Each row of the immutable packet table has the correct affine coefficients
-- statement:
--   At every port word, reading the row's selector, its stored column weights and the incoming mode coefficients gives the prescribed constant term and every signed variable coefficient.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, packet-entry coefficients. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_a7.hex_95.Def_SscPacketStorage

theorem ssc_d1_packet_stored_row {K X R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p m : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (ops : Ssc.D1.RingCode X) (one : X) (read : X→R)
    (correct : ops.Correct read) (unit : read one=1)
    (W : Fin n→Fin n→X) (Q : Fin n→L.Addresses→ℕ→X) (g : Fin r) (k : K)
    (ins : Fin m ≃ L.PacketIncoming p g k) (j : Fin (Ssc.D1.portsIn L.rowSide g).card) (args : List Bool) :
    let row := ops.readRow one args (L.storeRow ops W Q g k ins j)
    let expected := L.packetAffine (p:=p) (fun e l => read (W e l)) (fun e t l => read (Q e t l)) g k (L.packetCode g k args) j
    read row.1=expected.1 ∧ ∀ i, read (row.2.get i)=expected.2 (ins i) := by sorry
