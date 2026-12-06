-- Prove2me | Theorems.hex_50.hex_e9.Thm_ssc_d1_generated_packet_value
-- name    : ssc_d1_generated_packet_value
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:20:36.553692+00:00
-- url     : https://prove2.me/theorems/50e9bbda-4534-56d6-ace1-39f1fccace92
-- title:
--   Interpretation of generated packet vertices
-- statement:
--   For any local bit string, the packet table built in numerical mode order evaluates to the recursive packet scalar in the quotient ring.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c2.hex_69.Def_SscPacketBirth

open Ssc Ssc.D1

theorem ssc_d1_generated_packet_value {l r n a d k p : ℕ} (S : PacketBirth.Data l r n a d k p)
    (key : ChildGeometry.Group.Key (e:=n) (a:=a)) {f : Polynomial ℤ} (mon : f.Monic) (degree : f.natDegree=d+1)
    (coeff : ∀i : Fin (d+1),S.low.get i=(f.coeff i.val:ZMod (2^(p+1)))) (args : List Bool) :
    let decode := RingCode.decodeTower (d:=d) (t:=k) f (p+1)
    decode (S.ops.packetAt (S.scalar 1) (S.table key) args)=
      S.L.packetScalar (fun e j=>decode (S.W e j)) (fun e t j=>decode (S.Q e t j)) S.B.target S.β key
        (S.L.packetCode S.B.target key args) := by sorry
