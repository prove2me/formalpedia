-- Prove2me | Theorems.hex_57.hex_2d.Thm_DynBrooks_build_packed_bank_handlers
-- name    : DynBrooks.build_packed_bank_handlers
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:26:44.878549+00:00
-- url     : https://prove2.me/theorems/572d9927-ef90-5baa-bd11-f1b70aa337d4
-- title:
--   Implement four sparse-bank operations on a common packed physical memory
-- statement:
--   Construct the four physical sparse-bank operations on a common packed memory representation. Fetch uses an odd-address directory and even payload lanes. Put maintains a reverse row pointer and a dense unordered array with cached subtree minima. Pop removes one minimum, swaps in the last key, repairs the corresponding ancestor paths and compacts a retired page. Count reads the bank length. The blocks and their guard must be finite and independent of word width. With $z$ occupied cells, the budget is $O((1+\log(z+2))^2)$ ticks and $O(1+z)$ peak cells. The certificate must cover capacity failure before any invalid read completion.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Remaining multi-operation storage construction using the physical directory, swap-delete, straight-line RAM primitives, and physical ancestor-repair loop.

import Definitions.hex_11.hex_3c.Def_DynBrooks_PackedBankHandlers
import Definitions.hex_bc.hex_82.Def_DynBrooks_PackedPut
import Definitions.hex_28.hex_8b.Def_DynBrooks_RelocatePage
import Definitions.hex_f3.hex_db.Def_DynBrooks_TournamentRepairRAM
import Definitions.hex_81.hex_21.Def_DynBrooks_PackedPageMemory
import Definitions.hex_01.hex_f1.Def_DynApproxIdx_Main_UnsignedCompare

namespace DynBrooks

theorem build_packed_bank_handlers (hcmp : DynApproxIdx.Main.UnsignedCompareSpec)
    (hfetch : SparseFetchSpec) (hput : PackedPutSpec) (hmove : RelocatePageSpec)
    (hrepair : TournamentRepairRAMSpec)
    (hpages : ∀ {w : ℕ} (base banks stride : ℕ)
    (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (c : Config w)
    (aux : ℕ → BitVec w) (live : LiveDirectoryPages cells pages)
    (hstride : 0 < stride) (lanes : 4*banks ≤ stride)
    (capacity : 2*(base+stride*(cells.support.card+1)) < 2^w),
    let d := {c with mem := packedPageMemory base banks stride pages cells c.mem aux}
    BankPayloadView base banks d cells ∧
    DynApproxIdx.Main.usedCells d ≤
      ((base+stride*(cells.support.card+1)+cells.support.card : ℕ) : ℕ∞) ∧
    (∀ a, a%2 = 0 → a < 2*base → d.mem a = c.mem a) ∧
    (∀ key, (d.mem (directorySlot key)).toNat =
      2*stride*pageNumber pages (directorySlot key)))
    (htournament : (∀ i, (tournamentPath i).length ≤ Nat.clog 2 (i+2)) ∧
    ∀ n (keys cache : ℕ → ℕ), TournamentValid n keys cache →
      (0 < n → cache 1 ∈ denseKeys n keys ∧ ∀ k ∈ denseKeys n keys, cache 1 ≤ k) ∧
      (∀ v, TournamentValid (n+1) (insertedKeys n keys v) (insertedCache n keys cache v) ∧
        denseKeys (n+1) (insertedKeys n keys v) = insert v (denseKeys n keys)) ∧
      (∀ i, 0 < i → i ≤ n → Set.InjOn keys (Set.Icc 1 n) →
        TournamentValid (n-1) (erasedKeys n keys i) (erasedCache n keys cache i) ∧
          denseKeys (n-1) (erasedKeys n keys i) = (denseKeys n keys).erase (keys i)))
    (L : BankProgram) (hdirect : L.direct) : Nonempty (PackedBankHandlers L) := by sorry

end DynBrooks
