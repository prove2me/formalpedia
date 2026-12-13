-- Prove2me | Theorems.hex_75.hex_ed.Thm_DynApproxIdx_Main_native_good_prepared_decoder_rebase
-- name    : DynApproxIdx.Main.native_good_prepared_decoder_rebase
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T03:52:52.59142+00:00
-- url     : https://prove2.me/theorems/75ed7a98-4e3a-5abd-b94a-50618767e529
-- title:
--   A canonical ingress vocabulary safely extends the level zero decoder
-- statement:
--   If every identifier referenced by the old level-zero parse trees decodes to a symbol in the old vocabulary, and the level-zero name map is canonical there, extending the vocabulary canonically permits rebasing the level-zero decoder to the extended vocabulary. Every old referenced identifier keeps its decoded symbol and faithful context, while the named ingress identifier decodes to its new symbol; all level sequences are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing letter ingress, canonical ordered-name tables, and faithful parse-context invariants.

import Definitions.hex_29.hex_74.Def_DynApproxIdx_Main_NativeGoodPreparedDecoderRebase

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedDecoderRebase DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsSoundAdvance DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.PreparedParseContexts DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NativeNumericFormation

theorem native_good_prepared_decoder_rebase :
    NativeGoodPreparedDecoderRebase.Spec := by sorry
end DynApproxIdx.Main
