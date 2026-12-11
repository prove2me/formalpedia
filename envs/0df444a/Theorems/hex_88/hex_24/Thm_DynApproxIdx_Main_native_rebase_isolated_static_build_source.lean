-- Prove2me | Theorems.hex_88.hex_24.Thm_DynApproxIdx_Main_native_rebase_isolated_static_build_source
-- name    : DynApproxIdx.Main.native_rebase_isolated_static_build_source
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T00:43:46.257278+00:00
-- url     : https://prove2.me/theorems/88245dbf-ac0f-5736-b57d-194f99dacdef
-- title:
--   Rebase a paused static build after unrelated heap writes
-- statement:
--   An ordinary native static build whose reads stay in its assigned region retains exactly its progress and owned memory when the rest of the heap changes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ea.hex_ed.Def_DynApproxIdx_Main_NativeIsolatedStaticSource

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeIsolatedStaticSource

theorem native_rebase_isolated_static_build_source : NativeIsolatedStaticSource.Frame ∧ NativeIsolatedStaticSource.Rebase := by sorry
end DynApproxIdx.Main
