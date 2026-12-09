-- Prove2me | Theorems.hex_a5.hex_cb.Thm_DynBrooks_build_packed_bank_mutators
-- name    : DynBrooks.build_packed_bank_mutators
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:44:05.50115+00:00
-- url     : https://prove2.me/theorems/a5cb4b8f-44fd-585a-93a2-a4aa3cb7f9d3
-- title:
--   Implement put and pop on the common physical sparse-bank memory
-- statement:
--   Build the two mutating operations on the packed sparse-bank storage. The interface fixes the disjoint temporary and core register regions, where count words live, the payload interpretation, and exactly which physical registers can be overwritten without changing the invariant. The page representation, guarded fresh-page allocation, full-width directory primitives, physical relocation, abstract swap-delete and physical tournament repair are available. Put must create, update, or remove a value and maintain all reverse row pointers. Pop must erase the smallest occupied key or do nothing on an empty bank. The increasing-population capacity guard protects both operations. At old and new populations bounded by $z$, maintain $O(1+z)$ cells throughout and use $O((1+\log(z+2))^2)$ ordinary instructions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Residual storage construction for the two mutating primitives in the sparse-bank compiler.

import Definitions.hex_11.hex_3c.Def_DynBrooks_PackedBankHandlers
import Definitions.hex_bc.hex_82.Def_DynBrooks_PackedPut
import Definitions.hex_28.hex_8b.Def_DynBrooks_RelocatePage
import Definitions.hex_f3.hex_db.Def_DynBrooks_TournamentRepairRAM
import Definitions.hex_81.hex_21.Def_DynBrooks_PackedPageMemory
import Definitions.hex_01.hex_f1.Def_DynApproxIdx_Main_UnsignedCompare
import Definitions.hex_26.hex_c9.Def_DynBrooks_PackedBankMutators
import Definitions.hex_12.hex_b9.Def_DynBrooks_PackedPageAllocation

namespace DynBrooks

theorem build_packed_bank_mutators (hcmp : DynApproxIdx.Main.UnsignedCompareSpec)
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
    (hopen : PackedPageAllocationSpec)
    (L : BankProgram) (hdirect : L.direct) : Nonempty (PackedBankMutators L) := by sorry

end DynBrooks
