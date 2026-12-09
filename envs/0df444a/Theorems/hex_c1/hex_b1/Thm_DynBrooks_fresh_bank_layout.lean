-- Prove2me | Theorems.hex_c1.hex_b1.Thm_DynBrooks_fresh_bank_layout
-- name    : DynBrooks.fresh_bank_layout
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:24:32.18004+00:00
-- url     : https://prove2.me/theorems/c1b19885-5180-53d5-967c-c3c290343ff2
-- title:
--   Exact raw layout when a write activates a fresh shared bank page
-- statement:
--   Allocating a fresh physical row, then storing the first nonzero key, and repairing all its ancestors agrees word by word with the planned packed-bank layout. The physically zero subtree caches in the new leaf are correctly interpreted as the largest unsigned key before the first repair.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical fresh-insertion path of the sparse word-RAM bank compiler. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_52.hex_2a.Def_DynBrooks_FreshBankLayout

namespace DynBrooks

theorem fresh_bank_layout : FreshBankLayoutSpec := by sorry

end DynBrooks
