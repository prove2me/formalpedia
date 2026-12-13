-- Prove2me | Theorems.hex_73.hex_dc.Thm_DynApproxIdx_Main_native_bounded_fallback_query_physical
-- name    : DynApproxIdx.Main.native_bounded_fallback_query_physical
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T17:32:25.944966+00:00
-- url     : https://prove2.me/theorems/73dcead1-fafa-5be9-aa86-78aa6af51009
-- title:
--   Lift the bounded fallback query RAM proof to the compiled machine
-- statement:
--   The command-level fallback query proof lifts to the compiled word-RAM program under the stated word-width bound. Every run consumes the query input, appends the correct answer, advances to the end of the command, does not complete prematurely, preserves the coin position, and uses at most one new cell per machine step. Its time is bounded by the code-size factor times the fallback RAM cost, with no case distinction needed in the physical theorem.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; deterministic command-link theorem.

import Definitions.hex_8c.hex_bc.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryPhysical
import Theorems.hex_2d.hex_9b.Thm_DynApproxIdx_Main_native_bounded_fallback_query_ram
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedFallbackQueryPhysical DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_bounded_fallback_query_physical : NativeBoundedFallbackQueryPhysical.Spec := by sorry
end DynApproxIdx.Main
