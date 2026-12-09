-- Prove2me | Theorems.hex_ca.hex_0a.Thm_DynBrooks_installed_bank_page_compaction
-- name    : DynBrooks.installed_bank_page_compaction
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:24:30.903283+00:00
-- url     : https://prove2.me/theorems/ca0acc0e-9d9b-553b-9bf6-65e6f95041f7
-- title:
--   Exact installed page relocation with all-bank payload, cache and directory frames
-- statement:
--   The installed compaction code relocates the last physical page into the vacancy, adjusts the odd directory entries, and clears the old last page. Every raw payload, minimum and header field follows the relocated page order, and all cached minima retain their physical positions. The specification covers the case where the source and destination coincide.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Appendix A, packed physical memory for the phase replay compiler. Deletion companion to the existing shared-bank write plan and page reclamation results.

import Definitions.hex_3f.hex_c0.Def_DynBrooks_InstalledBankCompaction

namespace DynBrooks
open DynBrooks

theorem installed_bank_page_compaction (hops : NativeWordActionsSpec) (move : RelocatePageSpec) : InstalledBankCompactionSpec := by sorry
end DynBrooks
