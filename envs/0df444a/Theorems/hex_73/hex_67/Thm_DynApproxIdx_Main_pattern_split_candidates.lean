-- Prove2me | Theorems.hex_73.hex_67.Thm_DynApproxIdx_Main_pattern_split_candidates
-- name    : DynApproxIdx.Main.pattern_split_candidates
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:37:29.316166+00:00
-- url     : https://prove2.me/theorems/73679c86-f0d8-52c8-85d3-0a9fbf14c443
-- title:
--   Balanced construction and cardinality of the actual pattern split candidates
-- statement:
--   On every completed h-pass parse of a pattern, the actual cover-level oracle has a balanced partition of at most 5k max(1,h) intervals. At the maximum selected level v the full run encoding has at most t(2h+1) runs. The constructed split set contains exactly the valid indices within alpha positions of the first token or any run end, and has at most (5k max(1,h)(2h+1)+1)(2alpha+1) elements. This yields the candidate-size part of Lemma 7.14 with the paper's radius.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14, Computing SplitPts(P), original lines 1478–1497, pp. 36–37. Construction and cardinality of the actual split-point set.

import Definitions.hex_5c.hex_95.Def_DynApproxIdx_Main_PatternSplitNodes

namespace DynApproxIdx.Main

theorem pattern_split_candidates (P : List ℕ) (k alpha : ℕ)
    (ops : List FragmentPass) (layer : ℕ → List ParseSymbol)
    (hk : 0 < k) (hm : k < P.length) (path : CompressionPath layer 0 ops)
    (start : layer 0=P.map ParseSymbol.letter) (finished : (layer ops.length).length ≤ 1) :
    ∃ (I : List (ℕ × ℕ)) (v : ℕ),
      IsBMRDOutput k P.length (patternLevelOracle P ops) I v ∧
      I.length ≤ 5*k*max 1 ops.length ∧ v ≤ ops.length ∧
      (parseRuns (layer v)).length ≤ I.length*(2*ops.length+1) ∧
      (patternSplitNodes (layer v) alpha).card ≤ (5*k*max 1 ops.length*(2*ops.length+1)+1)*(2*alpha+1) ∧
      ∀ i, i∈patternSplitNodes (layer v) alpha ↔ i < (layer v).length ∧
        ∃ e, (e=0 ∨ (e < (layer v).length ∧ (layer v)[e]?≠(layer v)[e+1]?)) ∧
             e ≤ i+alpha ∧ i ≤ e+alpha := by sorry

end DynApproxIdx.Main
