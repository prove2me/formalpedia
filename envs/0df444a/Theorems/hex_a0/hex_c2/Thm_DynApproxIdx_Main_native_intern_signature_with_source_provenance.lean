-- Prove2me | Theorems.hex_a0.hex_c2.Thm_DynApproxIdx_Main_native_intern_signature_with_source_provenance
-- name    : DynApproxIdx.Main.native_intern_signature_with_source_provenance
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T02:25:03.904278+00:00
-- url     : https://prove2.me/theorems/a0c228dc-3e6a-5e0b-b5f0-a666041b99a1
-- title:
--   Track the immutable source nodes reused by native signature interning
-- statement:
--   A reachable node of the post-interning dictionary below the original allocator belongs to the original dictionary. New nodes lie in the actual allocated suffix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_76.hex_31.Def_DynApproxIdx_Main_NativeInternWithProvenance

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeInternWithProvenance

theorem native_intern_signature_with_source_provenance : NativeInternWithProvenance.Spec := by sorry
end DynApproxIdx.Main
