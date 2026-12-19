-- Prove2me | Theorems.hex_ad.hex_5f.Thm_P06_BinaryDAGBitEncoding
-- name    : P06_BinaryDAGBitEncoding
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T16:55:37.442893+00:00
-- url     : https://prove2.me/theorems/ad5f7864-68ab-5fdd-b85d-53c474744055
-- title:
--   Lossless encoding and explicit bit-length bound for truncated-circuit DAGs
-- statement:
--   For every finite source circuit and cutoff d, serializing the actual BinaryNode at each fixed-block address and then decoding with the same s,d recovers exactly the original ordered BinaryNode list. The decoder accepts a reference only when its gate, degree, and slot coordinates satisfy the corresponding Fin bounds. The graph has exactly s(d+1)(2(d+1)+1) generated nodes. Its bit length is bounded by 1 + 7s(d+1)(2(d+1)+1)(2K+2), where K=clog₂(M+1) and M is computed as the maximum of all fields actually present in the serialized node records, including every actual input label and every reference coordinate. This is a bit-length and lossless-decodability result only; it makes no construction-time, bit-time, polynomial-time, or complete PIT-equivalence claim.
-- source:
--   A machine-encoding refinement of the published P06_BinaryCircuitDAGTruncationModel (definition 28747f9d-a328-55fc-99c6-3cf773d5e3ba); the theorem is restricted to actual node round-trip, exact graph-node count, and encoded bit length.

import Definitions.hex_10.hex_ad.Def_P06_BinaryDAGBitEncodingModel
open PitAuditBinaryEncoding PitAuditCircuit

theorem P06_BinaryDAGBitEncoding {s : Nat} (d : Nat) (c : PitAuditCircuit.Circuit s) :
    PitAuditBinaryEncoding.dagDecoding d c (PitAuditBinaryEncoding.dagEncoding d c) =
      some (PitAuditBinaryEncoding.generatedBinaryNodes d c) ∧
    (PitAuditBinaryEncoding.generatedBinaryNodes d c).length =
      s * (d + 1) * PitAuditCircuit.layerWidth d ∧
    (PitAuditBinaryEncoding.dagEncoding d c).length ≤
      1 + (7 * (s * (d + 1) * PitAuditCircuit.layerWidth d)) *
        (2 * PitAuditBinaryEncoding.dagFieldBitWidth d c + 2) := by sorry
