-- Prove2me | Theorems.hex_b2.hex_2c.Thm_DynApproxIdx_Main_recompression_boundary_join
-- name    : DynApproxIdx.Main.recompression_boundary_join
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:10:08.73994+00:00
-- url     : https://prove2.me/theorems/b22ca382-e553-5c94-b8a8-7d5638bb1269
-- title:
--   Exact local joins for both shared parse passes, with a six-instruction native run-fusion kernel
-- statement:
--   At a cursor between separately compressed words, a single local operation recovers exactly the encoding of their concatenation for both maximal-run and half-compression. Each operation reads at most one encoded boundary row on each side. The run-row equality/arity decision executes in six native instructions on arbitrary word identifiers, gives the exact natural-number sum whenever it fits, and preserves input, output, coin cursor and all memory outside the three output and scratch cells during execution.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, the RunCompress and HalfCompress operators and the local behavior of a fragment under concatenation or splitting. Joining independently encoded sides by looking at their two boundary rows. Includes a native word-RAM arity fusion.

import Definitions.hex_c7.hex_8e.Def_DynApproxIdx_Main_ParseBoundaryJoin

namespace DynApproxIdx.Main

theorem recompression_boundary_join :
    (∀ p s : List ParseSymbol,
      closeParseCursor (joinRunEnds (parseRuns p).reverse (parseRuns s)) = parseRuns (p++s)) ∧
    (∀ (side : Finset ParseSymbol) (p s : List ParseSymbol),
      closeParseCursor (joinHalfEnds side p.getLast? s.head? (halfLevel side p).reverse
        (halfLevel side s)) = halfLevel side (p++s)) ∧
    RunFusionKernelSpec := by sorry

end DynApproxIdx.Main
