-- Prove2me | Theorems.hex_71.hex_17.Thm_DynBrooks_verify_fresh_bank_insert_arm
-- name    : DynBrooks.verify_fresh_bank_insert_arm
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:25:49.17123+00:00
-- url     : https://prove2.me/theorems/7117cc2a-6e69-5d6d-b5b9-43aa5d45c4e6
-- title:
--   The complete native first-occupant insertion arm realizes the updated bank layout
-- statement:
--   From its entry label to its exit, the fixed word-RAM branch allocates an absent odd bucket, updates the actual payload and local minimum, and repairs all banks along the new leaf path, preserving every unrelated physical field and staying within the logarithmic time allowance.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Fresh-bucket arm of the native shared-bank word-RAM insertion. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_a1.hex_23.Def_DynBrooks_FreshBankArm

namespace DynBrooks

theorem verify_fresh_bank_insert_arm (halloc : PhysicalBankChanges.InstalledBankPageImageSpec) (hput : InstalledBankPayloadSpec) (hrepair : InstalledBankRepairAllSpec) (hlayout : FreshBankLayoutSpec) (hplan : SharedBankWritePlanSpec) : PhysicalBankChanges.FreshBankArmSpec := by sorry

end DynBrooks
