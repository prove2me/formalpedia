-- Prove2me | Theorems.hex_d4.hex_d1.Thm_ssc_circuit_entry_parse
-- name    : ssc_circuit_entry_parse
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:35.388347+00:00
-- url     : https://prove2.me/theorems/d4d1dc6d-49d0-5fbd-bb22-37e6d40d7775
-- title:
--   Decode the equality tag and every Boolean circuit gate
-- statement:
--   Two-bit symbol packing and the prefix decoder recover the exact original entry program. The parser accepts constants, negation, conjunction, disjunction, empty circuits and equality entries.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem A.1, encoded Boolean vertex evaluator, p. 18

import Definitions.hex_da.hex_f8.Def_SscNetworkReader

theorem ssc_circuit_entry_parse (g : Ssc.Entry) (tail : List Ssc.Symbol) :
    Ssc.D1.Reader.readSymbols (g.encode.flatMap Ssc.symbolBits)=some g.encode ∧
    Ssc.D1.Reader.entry (g.encode++tail)=some (g,tail) := by sorry
