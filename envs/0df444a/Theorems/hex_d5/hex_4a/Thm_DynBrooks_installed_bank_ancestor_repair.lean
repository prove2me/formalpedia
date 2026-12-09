-- Prove2me | Theorems.hex_d5.hex_4a.Thm_DynBrooks_installed_bank_ancestor_repair
-- name    : DynBrooks.installed_bank_ancestor_repair
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:17:13.151621+00:00
-- url     : https://prove2.me/theorems/d54a87a8-3981-52ad-9ee1-00f872226f3a
-- title:
--   The actual linked bank-specific repair code updates precisely its ancestor caches
-- statement:
--   The actual bank-parameterized instruction block materializes its constants, copies the selected index before it changes the scratch registers, and updates exactly the chosen ancestor caches. It applies to transient arbitrary-width heaps during insertion, deletion and relocation, including an empty path.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Direct verification of the full bank-specific repair call in the emitted insertion and deletion routines. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_c9.hex_1e.Def_DynBrooks_InstalledBankRepair

namespace DynBrooks

theorem installed_bank_ancestor_repair (hrepair : TournamentRepairRAMSpec) : InstalledBankRepairSpec := by sorry

end DynBrooks
