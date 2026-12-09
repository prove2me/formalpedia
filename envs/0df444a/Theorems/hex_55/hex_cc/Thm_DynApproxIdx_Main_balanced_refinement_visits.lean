-- Prove2me | Theorems.hex_55.hex_cc.Thm_DynApproxIdx_Main_balanced_refinement_visits
-- name    : DynApproxIdx.Main.balanced_refinement_visits
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:03:35.598283+00:00
-- url     : https://prove2.me/theorems/55cc74a0-8b5f-5cfe-9153-6bd2b8f89796
-- title:
--   A bound on interval inspections over all descending weights
-- statement:
--   Start the two-phase refinement at weight $w$ with any list of intervals and any weight function. Count one inspection when phase one examines an interval and one when phase two breaks a surviving interval into smaller pieces. The total number of inspections is at most
--
--   $$(2k+1)(w+1).$$
--
--   The estimate applies to every initial list, including intermediate states of the algorithm.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, §6.1, Lemma 6.1 and Claim 6.2, pp. 22–23 (PDF pp. 24–25). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_73.hex_c6.Def_DynApproxIdx_Main_BalancedRefinement

namespace DynApproxIdx.Main

open BalancedRefinement

theorem balanced_refinement_visits (k m w : ℕ) (f : ℕ → ℕ → ℕ) (L : List Seg) :
    (refineLevels k m f w L).2 ≤ (2 * k + 1) * (w + 1) := by sorry

end DynApproxIdx.Main
