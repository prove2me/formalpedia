-- Prove2me | Theorems.hex_a7.hex_2c.Thm_DynApproxIdx_Main_median_terminal_light_interval
-- name    : DynApproxIdx.Main.median_terminal_light_interval
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:20:00.267741+00:00
-- url     : https://prove2.me/theorems/a72cd581-1a64-5eba-b250-e634674d1f15
-- title:
--   A median catalog handle gives logarithmic off-path routing without expanding reference strings
-- statement:
--   The median rank selects an existing word in every nonempty sorted catalog. At the first position where an unexhausted query differs from this reference, the maximal terminal interval sharing the query prefix lies entirely on one side of the median and contains at most half the catalog, including when there are duplicates.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, reference-path choice for static errata constructions with LCP access.

import Definitions.hex_2c.hex_f9.Def_DynApproxIdx_Main_MedianReference

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.MedianReference DynApproxIdx.Main.TerminalPrefixSearch

theorem median_terminal_light_interval (keys : List Word) (p : Word)
    (sorted : ∀ i j (hi : i<keys.length) (hj : j<keys.length), i≤j → keys[i]≤keys[j])
    (diff : lcp (pivot keys) p < p.length) :
    let query := offPrefix keys p
    let lo := run false query keys
    let hi := run true query keys
    (∀ i (valid : i < keys.length), (lo.1 ≤ i ∧ i < hi.1) ↔ query <+: keys[i]) ∧
    2*(hi.1-lo.1) ≤ keys.length ∧ (lo.1 ≥ keys.length/2+1 ∨ hi.1 ≤ keys.length/2) ∧
    (keys ≠ [] → pivot keys ∈ keys) := by sorry
end DynApproxIdx.Main
