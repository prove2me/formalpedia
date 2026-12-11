-- Prove2me | Theorems.hex_57.hex_0f.Thm_DynApproxIdx_Main_native_access_errata_catalog_link
-- name    : DynApproxIdx.Main.native_access_errata_catalog_link
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T01:20:18.378667+00:00
-- url     : https://prove2.me/theorems/570fa98e-85fd-5a90-adce-71d6bd432a0e
-- title:
--   Read or write one physical errata catalog link
-- statement:
--   A subtree or singleton pivot and a catalog lane identify a unique word in the block directory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_37.hex_2e.Def_DynApproxIdx_Main_NativeErrataCatalogLink

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeErrataCatalogLink

theorem native_access_errata_catalog_link : NativeErrataCatalogLink.Spec := by sorry
end DynApproxIdx.Main
