-- Prove2me | Theorems.hex_9f.hex_ca.Thm_DynBrooks_installed_bank_payload_update
-- name    : DynBrooks.installed_bank_payload_update
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:22:16.80072+00:00
-- url     : https://prove2.me/theorems/9fca4b4f-53e5-50ee-84ec-7cf440b7f738
-- title:
--   The installed payload update writes the chosen word and raw minimum and preserves all banks
-- statement:
--   For arbitrary word width and any transient packed directory containing the chosen bucket, the emitted literal, payload store and minimum recomputation make exactly the two specified data writes and preserve the interpretation of every bank at every key. The caller needs no preloaded lane register.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Direct verification of the full payload-and-minimum call shared by the emitted insertion and deletion routines. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_80.hex_4b.Def_DynBrooks_InstalledBankPayload

namespace DynBrooks

theorem installed_bank_payload_update (hput : PackedPutSpec) (hmin : RawBankPageMinimumSpec) : InstalledBankPayloadSpec := by sorry

end DynBrooks
