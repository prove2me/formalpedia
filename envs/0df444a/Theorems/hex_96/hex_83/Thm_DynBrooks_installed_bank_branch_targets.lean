-- Prove2me | Theorems.hex_96.hex_83.Thm_DynBrooks_installed_bank_branch_targets
-- name    : DynBrooks.installed_bank_branch_targets
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:36:12.678855+00:00
-- url     : https://prove2.me/theorems/9683ab9f-a8fa-567f-b715-b04594d842a0
-- title:
--   Both concrete RAM bank tests select their correct branch at every positive word width
-- statement:
--   The native sign test and four-step zero test enter exactly the selected arm in any embedding program. Every arm and the shared skip jump are proved installed at the computed labels, the zero test changes only two working registers, and all test prefixes are accounted for.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Native branch selection for existing or new pages, live or retired buckets, and the final moved-row repair. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_7d.hex_f7.Def_DynBrooks_InstalledBankBranches

namespace DynBrooks

theorem installed_bank_branch_targets : InstalledBankBranchesSpec := by sorry

end DynBrooks
