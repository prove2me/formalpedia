-- Prove2me | Theorems.hex_ba.hex_dd.Thm_DynApproxIdx_Main_unsigned_compare_ram_block
-- name    : DynApproxIdx.Main.unsigned_compare_ram_block
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:41:54.416907+00:00
-- url     : https://prove2.me/theorems/badd54de-2178-5f17-931a-b401031d8b93
-- title:
--   A relocatable RAM block compares full-width unsigned keys in at most five instructions
-- statement:
--   A finite word-RAM program contains a comparison block at an arbitrary entry address. Its two key cells hold arbitrary $w$-bit words, and its sole scratch cell is distinct from both. The machine reaches the designated less-than continuation exactly when the first unsigned value is smaller, and otherwise reaches the other continuation. The program counter stays within the block before this exit. For initial space $S$, the instruction count $t$ and peak space obey $$3\le t\le5,\qquad S_{\rm peak}\le S+1.$$ Every prefix preserves both key cells, all other nonscratch memory, the input, output and coin cursor. After the first instruction the scratch cell is the only possible addition to the set of cells written. This permits unrestricted addresses in ordered sparse-memory banks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original RAM primitive for comparisons in linked code implementing sparse memory, used in the periodic rebuilding construction.

import Definitions.hex_01.hex_f1.Def_DynApproxIdx_Main_UnsignedCompare

namespace DynApproxIdx.Main

theorem unsigned_compare_ram_block : UnsignedCompareSpec := by sorry

end DynApproxIdx.Main
