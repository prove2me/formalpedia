-- Prove2me | Theorems.hex_c2.hex_00.Thm_DynBrooks_packed_directory_representation
-- name    : DynBrooks.packed_directory_representation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:40:16.817163+00:00
-- url     : https://prove2.me/theorems/c2006eb5-30bf-5c4a-9be8-f946e01d354a
-- title:
--   Every compact page order realizes all sparse-bank payloads in linear physical space
-- statement:
--   A family of finite-support word-RAM banks has $z$ total nonzero entries, with $B$ bank lanes, register-prefix length $d$, and positive row stride $r\ge 4B$. Take any ordering without repetition of its occupied odd directory addresses. Assign arbitrary words to the register prefix and to the unused heap lanes. If the machine word can hold $2(d+r(z+1))$, the ordinary one-memory RAM built from this layout represents every input key of every bank, preserves all assigned registers, and maps the odd directory addresses to their exact compact page displacements. The actual number of nonzero physical cells obeys $$S_{\rm physical}\le d+r(z+1)+z.$$ Allowing every compact page order permits deletion to relocate the final page. The count includes all auxiliary words and does not charge the size of the full key universe.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original construction and nonzero-space proof for dense payload pages and a sparse odd-address directory.

import Definitions.hex_81.hex_21.Def_DynBrooks_PackedPageMemory

namespace DynBrooks

theorem packed_directory_representation {w : ℕ} (base banks stride : ℕ)
    (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (c : Config w)
    (aux : ℕ → BitVec w) (live : LiveDirectoryPages cells pages)
    (hstride : 0 < stride) (lanes : 4*banks ≤ stride)
    (capacity : 2*(base+stride*(cells.support.card+1)) < 2^w) :
    let d := {c with mem := packedPageMemory base banks stride pages cells c.mem aux}
    BankPayloadView base banks d cells ∧
    DynApproxIdx.Main.usedCells d ≤
      ((base+stride*(cells.support.card+1)+cells.support.card : ℕ) : ℕ∞) ∧
    (∀ a, a%2 = 0 → a < 2*base → d.mem a = c.mem a) ∧
    (∀ key, (d.mem (directorySlot key)).toNat =
      2*stride*pageNumber pages (directorySlot key)) := by sorry

end DynBrooks
