-- Prove2me | Theorems.hex_58.hex_e1.Thm_DynApproxIdx_Main_native_good_prepared_indexed_decoder_rebase
-- name    : DynApproxIdx.Main.native_good_prepared_indexed_decoder_rebase
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T04:09:34.409262+00:00
-- url     : https://prove2.me/theorems/58e1fdfb-4969-545c-aefa-c16472871a27
-- title:
--   Modeled identifier bounds and canonical names safely extend the decoder
-- statement:
--   If a level-zero dictionary is modeled by a duplicate-free vocabulary and the old name map is its canonical index map, every identifier referenced by a faithful parse context is in range. Faithfulness then identifies its decoded symbol in the vocabulary. Extending the vocabulary can safely rebase the decoder while preserving old contexts and sequences and decoding the newly named ingress identifier correctly.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing canonical vocabulary and faithful parse-context invariants.

import Definitions.hex_29.hex_44.Def_DynApproxIdx_Main_NativeGoodPreparedIndexedDecoderRebase
import Theorems.hex_75.hex_ed.Thm_DynApproxIdx_Main_native_good_prepared_decoder_rebase

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedIndexedDecoderRebase DynApproxIdx.Main.NativeGoodPreparedDecoderRebase DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeFaithfulExtend DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.PreparedParseContexts

theorem native_good_prepared_indexed_decoder_rebase :
    NativeGoodPreparedIndexedDecoderRebase.Spec := by sorry
end DynApproxIdx.Main
