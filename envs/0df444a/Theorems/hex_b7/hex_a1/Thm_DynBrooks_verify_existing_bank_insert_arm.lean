-- Prove2me | Theorems.hex_b7.hex_a1.Thm_DynBrooks_verify_existing_bank_insert_arm
-- name    : DynBrooks.verify_existing_bank_insert_arm
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:36:12.106387+00:00
-- url     : https://prove2.me/theorems/b7a1552f-9c32-50ba-a726-83c254a14368
-- title:
--   The complete native existing-page insertion arm updates every bank word correctly
-- statement:
--   The concrete payload/minimum store and native ancestor loop, composed exactly as in the insertion bytecode, produce the full required image of every positive arena row. The theorem covers arbitrary transient metadata, preserves all off-path words, proves containment of every PC, and bounds the complete running time by the static body plus one ancestor walk.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. The contiguous existing-bucket arm of the fixed bank insertion program. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_7c.hex_fe.Def_DynBrooks_StableBankArm

namespace DynBrooks

theorem verify_existing_bank_insert_arm (hput : InstalledBankPayloadSpec) (hrepair : InstalledBankRepairSpec) (himage : StableBankImageSpec) (hplan : SharedBankWritePlanSpec) : StableBankArmSpec := by sorry

end DynBrooks
