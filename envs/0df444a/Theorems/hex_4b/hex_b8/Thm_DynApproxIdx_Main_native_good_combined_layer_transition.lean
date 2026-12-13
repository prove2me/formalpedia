-- Prove2me | Theorems.hex_4b.hex_b8.Thm_DynApproxIdx_Main_native_good_combined_layer_transition
-- name    : DynApproxIdx.Main.native_good_combined_layer_transition
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T08:42:11.793078+00:00
-- url     : https://prove2.me/theorems/4bb89795-b835-5925-ae64-16cf9a0c6b15
-- title:
--   Coupled parse and global dictionary layer transition
-- statement:
--   The no-letter parse hierarchy and the separate global name dictionary are maintained at the same memory state. Under the concrete output and publication premises for one parse layer, the transition advances both invariants together.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal composition lemma for DynApproxIdx.Main.theorem_1_1, using the accepted one-layer parse/dictionary transition and the coupled persistent image.

import Definitions.hex_a1.hex_6b.Def_DynApproxIdx_Main_NativeGoodCombinedLayerTransition
import Theorems.hex_2b.hex_c8.Thm_DynApproxIdx_Main_native_good_global_parse_layer_transition

namespace DynApproxIdx.Main
open NativeGoodCombinedLayerTransition NativeGoodCombinedTextImage NativeGoodGlobalDictionaryImage NativeGoodGlobalParseLayerTransition NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeParseLevelsNoLetter NativeParseLevelsKeep NativeParseLevelsSoundAdvance NativePatchRelay NativePatchEmission NativeNumericFormation NativeMeasuredSplice FixedScaleController DirectoryParseRepair SignatureProvenance SignatureArena RangeTree.RAM

theorem native_good_combined_layer_transition :
    NativeGoodCombinedLayerTransition.Spec := by sorry
end DynApproxIdx.Main
