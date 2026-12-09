-- Prove2me | Theorems.hex_68.hex_4e.Thm_DynBrooks_verify_physical_bank_insert
-- name    : DynBrooks.verify_physical_bank_insert
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:55:10.228051+00:00
-- url     : https://prove2.me/theorems/684e46ef-a0fd-51e9-a7b6-4d140b3986e9
-- title:
--   Verify the concrete word-RAM compact sparse-bank insertion program
-- statement:
--   Verify the explicit fixed program for inserting one nonzero full-width word at a previously absent key. The code checks capacity before mutating counts, decodes the odd directory, and branches on whether the bucket already has a page. An existing row receives one payload update and one repair. A new row is appended, initialized and linked, then the code repairs all statically named banks. The implementation uses four sentinel metadata temporaries, clears them at its endpoint, and returns to the specified continuation. Prove its machine execution and asymptotic bounds for all embeddings, tapes and widths.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Universal execution of the supplied finite insertion code, with no remaining choice of compiler.

import Definitions.hex_47.hex_29.Def_DynBrooks_PhysicalBankChanges
import Definitions.hex_12.hex_b9.Def_DynBrooks_PackedPageAllocation

namespace DynBrooks

theorem verify_physical_bank_insert (hput : PackedPutSpec) (hrepair : TournamentRepairRAMSpec) (hopen : PackedPageAllocationSpec)
    (hstorage : SharedBankStorageSpec) (hminimum : RawBankPageMinimumSpec) (hplan : SharedBankWritePlanSpec) :
    ∀ R B, PhysicalBankChanges.Executes R B true := by sorry

end DynBrooks
