-- Prove2me | Theorems.hex_59.hex_b3.Thm_DynApproxIdx_Main_fixed_workload_parse_depth
-- name    : DynApproxIdx.Main.fixed_workload_parse_depth
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:54:19.428257+00:00
-- url     : https://prove2.me/theorems/59b3486b-9e0d-5875-a1e1-d18721ccedb3
-- title:
--   One logarithmic number of shared parsing rounds suffices for all fragments of an actual restricted workload
-- statement:
--   For an s-restricted workload, the construction covers every substring of every actual text version and its reversal, and of every encountered pattern of length at most the text length plus k in both orientations. The sum of the initial adjacency counts over the constructed family is at most s^16. After 3(b+16)⌈log₂ s⌉ independent shared run/half rounds, the probability that any such string is unfinished is at most 1/s^b for every natural b. These guarantees are simultaneous although the internal strings and queried fragments can be selected adaptively.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3.2 and 5, and Appendix B, lines 2309–2343, pp. 57–58 (PDF pp. 59–60). An explicit simultaneous parse-depth bound for the oblivious family, independent of the order of its internal lookups.

import Definitions.hex_c6.hex_56.Def_DynApproxIdx_Main_FixedParseFamily

namespace DynApproxIdx.Main

theorem fixed_workload_parse_depth (k s b : ℕ) (σ : List Op) (hk : 1 ≤ k) (hs : RestrictedSeq k s σ) :
    (∀ i ≤ σ.length, ∀ U ∈ [textAt σ i,(textAt σ i).reverse], ∀ a z, a ≤ z → z ≤ U.length →
      (PMEdits.Main.frag U a z).map ParseSymbol.letter ∈ workloadForest s σ) ∧
    (∀ i κ P, σ[i]?=some (.qry κ P) → P.length ≤ (textAt σ i).length+k →
      ∀ U ∈ [P,P.reverse], ∀ a z, a ≤ z → z ≤ U.length →
       (PMEdits.Main.frag U a z).map ParseSymbol.letter ∈ workloadForest s σ) ∧
    forestEdges (workloadForest s σ) ≤ s^16 ∧
      depthTail (3*((b+16)*Nat.clog 2 s)) (workloadForest s σ) ≤ 1/(s : ℚ)^b := by sorry

end DynApproxIdx.Main
