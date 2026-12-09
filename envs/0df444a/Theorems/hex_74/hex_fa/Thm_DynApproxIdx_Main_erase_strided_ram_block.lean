-- Prove2me | Theorems.hex_74.hex_fa.Thm_DynApproxIdx_Main_erase_strided_ram_block
-- name    : DynApproxIdx.Main.erase_strided_ram_block
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:20:39.484037+00:00
-- url     : https://prove2.me/theorems/74fae71f-e905-50a5-aed6-db44f789f1ca
-- title:
--   A five-instruction RAM loop clears a strided arena slice in exactly 5m + 2 steps
-- statement:
--   Consider a finite word-RAM program containing a five-instruction erase loop at an arbitrary entry address. Its registers hold a pointer, a nonnegative signed count $m$, one, zero and a stride. Suppose all $m$ data addresses fit the word and are disjoint from the five reserved registers. After $5m+2$ host instructions the program counter is at the following instruction, the pointer has advanced by $m$ strides, and precisely the designated data addresses have been set to zero. All other data values, input, output and coin cursor are preserved. At every intermediate step the number of nonzero cells is at most its initial value plus two.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original implementation lemma for reuse of retired RAM storage in Appendix A, lines 2231–2269, and the space model of §3.2. The instruction semantics are DynBrooks_Machine.

import Definitions.hex_9b.hex_ad.Def_DynApproxIdx_Main_RetirementSweep

namespace DynApproxIdx.Main

theorem erase_strided_ram_block : EraseBlockSpec := by sorry

end DynApproxIdx.Main
