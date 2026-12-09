-- Prove2me | Theorems.hex_be.hex_ac.Thm_DynApproxIdx_Main_native_splice_source_provenance
-- name    : DynApproxIdx.Main.native_splice_source_provenance
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:14:14.080306+00:00
-- url     : https://prove2.me/theorems/beac0c05-baeb-5136-aa51-df4f9e0af5d4
-- title:
--   Persistent native ordinal splice reuses old nodes only from its two operand trees
-- statement:
--   The checked word-RAM splice returns its specified ordered tree within the original time and allocation bounds. Every physical output node below the starting allocation cursor was reachable from the original sequence or its replacement in the initial memory. The two operand trees may overlap. The property supports cache reuse for locally updated parse and anchor indexes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, persistent measured sequence splices used by the local dynamic index.

import Definitions.hex_89.hex_dd.Def_DynApproxIdx_Main_NativeSpliceProvenance

namespace DynApproxIdx.Main
open DynApproxIdx.Main.SignatureProvenance

theorem native_splice_source_provenance : NativeSpliceProvenanceSpec := by sorry
end DynApproxIdx.Main
