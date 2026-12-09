-- Prove2me | Theorems.hex_95.hex_b9.Thm_DynApproxIdx_Main_window_search_geometry
-- name    : DynApproxIdx.Main.window_search_geometry
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:49:36.440214+00:00
-- url     : https://prove2.me/theorems/95b99b52-e161-577d-9ea0-20548470ad70
-- title:
--   Actual Hamming and edit searches on the clipped windows meet the block recovery bounds
-- statement:
--   For pattern length m>k, use the actual Hamming or edit occurrence positions returned by searching the clipped extended block B_i=T[im..min(t,(i+2)m+k)), translated to global coordinates. These local runs are sound, find every occurrence in their center, and return starts in at most three consecutive centers. Consequently sound seeds covering the right-isolated starts yield all the hypotheses of marked-block recovery. Independently, every local window of width at most m+3k has at most 4k+1 distinct actual starts. This applies to the actual substring search for either distance.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, lines 1899–1911 and 1954–75, pp. 47–48 (PDF pp. 49–50).

import Definitions.hex_7c.hex_12.Def_DynApproxIdx_Main_WindowSearch

namespace DynApproxIdx.Main

theorem window_search_geometry (k : ℕ) (P T : List ℕ) (κ : QKind) (hk : k < P.length)
    (seeds : Finset ℕ) (hs : seeds ⊆ occurrenceStarts k P T κ)
    (hc : ∀ a ∈ occurrenceStarts k P T κ, a ∈ seeds ∨
      ∃ b ∈ occurrenceStarts k P T κ, a < b ∧ b < a + P.length) :
    RecoveryGeometry T.length P.length (occurrenceStarts k P T κ) seeds (extendedStarts k P T κ) ∧
      ∀ lo hi, hi - lo ≤ P.length + 3*k → (windowStarts k P T κ lo hi).card ≤ 4*k+1 := by sorry

end DynApproxIdx.Main
