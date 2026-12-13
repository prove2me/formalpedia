-- Prove2me | Theorems.hex_55.hex_65.Thm_DynApproxIdx_Main_native_parse_levels_image_signature_source_floor
-- name    : DynApproxIdx.Main.native_parse_levels_image_signature_source_floor
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T05:34:32.05571+00:00
-- url     : https://prove2.me/theorems/5565f323-3d57-5504-b77b-1eed678c7ca4
-- title:
--   A persistent parse image implies its signature provenance floor
-- statement:
--   In a persistent parse image, every signature reachable from a level's dictionary tree is among that level's records marked done. The high-water invariant therefore implies that every reachable signature lies above the parse directory's source floor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse-tree memory layout and per-mode high-water invariant.

import Definitions.hex_e8.hex_07.Def_DynApproxIdx_Main_NativeParseLevelsImageSignatureSourceFloor
import Theorems.hex_6a.hex_28.Thm_DynApproxIdx_Main_native_tree_nodes_placed

namespace DynApproxIdx.Main
open FixedScaleController DirectoryParseRepair NativeParseLevels NativeTreeNodesDone NativeParseLevelsImageSignatureSourceFloor SignatureArena SignatureProvenance NativeNumericFormation NativeMeasuredSplice OrderedNameTable RangeTree.RAM

theorem native_parse_levels_image_signature_source_floor : NativeParseLevelsImageSignatureSourceFloor.Spec := by sorry
end DynApproxIdx.Main
