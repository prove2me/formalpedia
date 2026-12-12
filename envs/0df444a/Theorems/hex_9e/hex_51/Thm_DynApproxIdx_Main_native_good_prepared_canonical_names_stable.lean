-- Prove2me | Theorems.hex_9e.hex_51.Thm_DynApproxIdx_Main_native_good_prepared_canonical_names_stable
-- name    : DynApproxIdx.Main.native_good_prepared_canonical_names_stable
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T10:42:38.15189+00:00
-- url     : https://prove2.me/theorems/9e51a9c6-0cda-5df4-a1d9-d5f9490aa320
-- title:
--   Letter ingress preserves canonical indices of existing symbols
-- statement:
--   A prepared letter edit extends its old duplicate-free vocabulary by appending names. Consequently, every symbol already in the old vocabulary has the same canonical list index after ingress.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, expressing the stable identifier invariant needed by incremental parse edits.

import Definitions.hex_a3.hex_ca.Def_DynApproxIdx_Main_NativeGoodPreparedCanonicalNamesStable

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedCanonicalNamesStable DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.OrderedNameTable

theorem native_good_prepared_canonical_names_stable : NativeGoodPreparedCanonicalNamesStable.Spec := by sorry
end DynApproxIdx.Main
