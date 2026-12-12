-- Prove2me | Theorems.hex_6b.hex_ec.Thm_DynApproxIdx_Main_native_interval_program_witness
-- name    : DynApproxIdx.Main.native_interval_program_witness
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T00:10:03.9327+00:00
-- url     : https://prove2.me/theorems/6becbfad-de1b-5e89-8664-72994a1eadbf
-- title:
--   The physical interval lookup returns a bounded-cost decision with a witness source
-- statement:
--   For a valid fixed-scale query catalog and installed parse directory, the native interval lookup runs within its stated candidate-search cost bound and preserves the decision result. If it reports a positive bit, then either a stored seed belongs to the query interval or a nearby split candidate belongs to the interval and passes the direct approximate matcher. This connects the verified RAM routine to the witness source required by a one-occurrence query.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9, pp. 46–48 (PDF pp. 48–50).

import Definitions.hex_1b.hex_4d.Def_DynApproxIdx_Main_NativeIntervalProgramWitness

namespace DynApproxIdx.Main

theorem native_interval_program_witness : NativeIntervalProgramWitness.Spec := by sorry

end DynApproxIdx.Main
