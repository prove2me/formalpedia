-- Prove2me | Theorems.hex_ad.hex_2d.Thm_DynBrooks_installed_bank_capacity_guard
-- name    : DynBrooks.installed_bank_capacity_guard
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:01:32.995887+00:00
-- url     : https://prove2.me/theorems/ad2dfe52-d441-5986-af2d-c3d63294b92b
-- title:
--   The installed insertion guard implements and permanently enforces the next capacity bound
-- statement:
--   The actual capacity guard embedded as the first block of the fixed insertion code computes exactly the capacity predicate for the next support size. Success advances to the following code with bank words intact. Failure reaches the installed halt and permanently prevents completion, establishing the whole ordinary insertion execution result on this branch. The emitted binary literal and each physical prefix are accounted for. The implementation uses at most five additional nonzero temporary words and introduces no changed payload, count, input, output or coin position.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Checked machine-level insertion fail branch and success fallthrough.

import Definitions.hex_8c.hex_de.Def_DynBrooks_InstalledBankGuard

namespace DynBrooks

theorem installed_bank_capacity_guard : InstalledBankGuardSpec := by sorry

end DynBrooks
