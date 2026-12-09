-- Prove2me | Theorems.hex_67.hex_2f.Thm_DynBrooks_installed_bank_mutation_metadata
-- name    : DynBrooks.installed_bank_mutation_metadata
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:26:57.809583+00:00
-- url     : https://prove2.me/theorems/672f04f4-352a-51a8-8622-05d50ca910fd
-- title:
--   The native bank mutation prefix, counters and exit implement their exact word operations
-- statement:
--   The directory prefix reads the odd slot of a full-width key and divides the stored displacement by the packed stride to extract its compact row. The count block updates exactly the global and selected-bank counters with native word arithmetic. The final block clears all four transient metadata cells and jumps to its continuation. All other words and all intermediate program counters are accounted for.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical address, population and continuation setup shared by the two concrete bank mutators. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_d6.hex_53.Def_DynBrooks_InstalledBankMetadata

namespace DynBrooks

theorem installed_bank_mutation_metadata : InstalledBankMetadataSpec := by sorry

end DynBrooks
