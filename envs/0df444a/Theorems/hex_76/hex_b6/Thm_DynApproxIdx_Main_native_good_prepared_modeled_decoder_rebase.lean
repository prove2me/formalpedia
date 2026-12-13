-- Prove2me | Theorems.hex_76.hex_b6.Thm_DynApproxIdx_Main_native_good_prepared_modeled_decoder_rebase
-- name    : DynApproxIdx.Main.native_good_prepared_modeled_decoder_rebase
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T04:02:30.079835+00:00
-- url     : https://prove2.me/theorems/76b6ccac-df98-5d94-9ada-ab381b4cb9a3
-- title:
--   A modeled vocabulary supplies the conditions for safe decoder rebasing
-- statement:
--   When a level-zero dictionary is modeled by the old ordered vocabulary and uses its canonical decoder and names, every identifier in an encoded parse context refers to a symbol of that vocabulary. Extending the vocabulary therefore supports the decoder rebase that preserves all old parse contexts and sequences while decoding the named ingress identifier to its new symbol.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing canonical vocabulary and faithful parse-context invariants.

import Definitions.hex_ec.hex_f4.Def_DynApproxIdx_Main_NativeGoodPreparedModeledDecoderRebase
import Theorems.hex_75.hex_ed.Thm_DynApproxIdx_Main_native_good_prepared_decoder_rebase

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedModeledDecoderRebase DynApproxIdx.Main.NativeGoodPreparedDecoderRebase DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeFaithfulExtend DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.MeasuredSequence

theorem native_good_prepared_modeled_decoder_rebase :
    NativeGoodPreparedModeledDecoderRebase.Spec := by sorry
end DynApproxIdx.Main
