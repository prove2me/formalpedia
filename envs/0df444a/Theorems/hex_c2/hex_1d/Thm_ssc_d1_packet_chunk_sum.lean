-- Prove2me | Theorems.hex_c2.hex_1d.Thm_ssc_d1_packet_chunk_sum
-- name    : ssc_d1_packet_chunk_sum
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:28.205733+00:00
-- url     : https://prove2.me/theorems/c21df27e-caf6-50d3-94dd-0e586e18301a
-- title:
--   Packet coefficient as a binary sum
-- statement:
--   The sum over fixed-width words equals the target coefficient, including invalid assignments with zero weight.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_aa.hex_c9.Def_SscChunkChoice

open Ssc Ssc.D1

theorem ssc_d1_packet_chunk_sum {R : Type} [CommSemiring R] {m : ℕ} (rows : List (R × (Fin m→R)))
    (target : Fin m→ℕ) (w : ℕ) (room : m+1≤2^w) :
    let r := rows.length
    (∑ j : Fin (2^(r*w)), ((ChunkChoice.read (r:=r) (m:=m) w (ChunkChoice.digits (r*w) j.val)).map
      (packetChoice rows target)).getD 0)=packetCoeff rows target := by sorry
