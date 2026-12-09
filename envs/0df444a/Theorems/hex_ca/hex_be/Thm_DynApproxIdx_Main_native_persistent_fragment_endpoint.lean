-- Prove2me | Theorems.hex_ca.hex_be.Thm_DynApproxIdx_Main_native_persistent_fragment_endpoint
-- name    : DynApproxIdx.Main.native_persistent_fragment_endpoint
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:19:01.861694+00:00
-- url     : https://prove2.me/theorems/cabeba23-a631-5ebc-8f23-5ff2ee41618d
-- title:
--   Persistent native parse reads return the canonical fragment endpoint and compressed parent cut
-- statement:
--   The linked program reads a persistent balanced parse row and its stored numeric summaries. For either end of a fragment and either compression mode it returns the canonical symbol identifier, the exact number of withheld tokens, and the next-row cut. It uses two measured tree paths and a reusable nine-word patch. Its instruction bound is a fixed constant times the tree height plus one, and it preserves all unrelated memory, input and output and consumes no random bits. The empty level is included.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 4–5 and 9: canonical fragment comparison and the LCE queries on bounded search windows. This lemma realizes a level endpoint of the comparison on the persistent numeric parse.

import Definitions.hex_92.hex_26.Def_DynApproxIdx_Main_NativeFragmentEndpoint

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFragmentEndpoint

theorem native_persistent_fragment_endpoint : NativeEndpointSpec ∧ LinkedEndpointSpec := by sorry
end DynApproxIdx.Main
