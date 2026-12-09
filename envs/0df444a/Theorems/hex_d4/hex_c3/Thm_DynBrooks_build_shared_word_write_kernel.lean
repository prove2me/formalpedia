-- Prove2me | Theorems.hex_d4.hex_c3.Thm_DynBrooks_build_shared_word_write_kernel
-- name    : DynBrooks.build_shared_word_write_kernel
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:19:48.00808+00:00
-- url     : https://prove2.me/theorems/d4c39868-2d61-50c8-8835-e48d05b8e739
-- title:
--   Implement a relocatable raw store on compact shared directory pages
-- statement:
--   For a statically named bank, build one finite ordinary word-RAM subroutine that reads an arbitrary unsigned key from register 6 and a value from register 10, and implements a sparse finite-map update. The physical invariant specifies every directory, payload and tournament word and all populations. Positive-over-positive writes already have a fully verified eight-instruction implementation. On insertion or deletion the subroutine must maintain the dense globally shared page order, raw per-bank local minima, and complemented subtree minima. Certified allocation, page reclamation and logarithmic physical repair are supplied. A capacity failure may stall permanently. In-capacity executions have linear peak cell usage and at most squared logarithmic time in the larger support size.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Remaining full-word store implementation for the shared packed-bank arena.

import Definitions.hex_18.hex_88.Def_DynBrooks_SharedWriteKernel
import Definitions.hex_01.hex_f1.Def_DynApproxIdx_Main_UnsignedCompare
import Definitions.hex_75.hex_85.Def_DynBrooks_PackedPageReclamation
import Definitions.hex_12.hex_b9.Def_DynBrooks_PackedPageAllocation
import Definitions.hex_1f.hex_13.Def_DynBrooks_SharedBankOverwrite

namespace DynBrooks

theorem build_shared_word_write_kernel (hcmp : DynApproxIdx.Main.UnsignedCompareSpec) (hfetch : SparseFetchSpec)
    (hput : PackedPutSpec) (hmove : RelocatePageSpec) (hrepair : TournamentRepairRAMSpec)
    (hopen : PackedPageAllocationSpec) (hclose : PackedPageReclamationSpec)
    (hrows : SharedPageTournamentSpec) (hstorage : SharedBankStorageSpec)
    (hover : SharedBankOverwriteSpec) : ∀ R B, Nonempty (SharedWriteKernel R B) := by sorry

end DynBrooks
