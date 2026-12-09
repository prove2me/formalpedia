-- Prove2me | Theorems.hex_c5.hex_79.Thm_DynApproxIdx_Main_native_pattern_split
-- name    : DynApproxIdx.Main.native_pattern_split
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:48:49.987904+00:00
-- url     : https://prove2.me/theorems/c5791f9a-7a63-50a0-9dd5-e3d5c5193c48
-- title:
--   Native balanced partition output selects a bounded split-candidate layer with an optimal edit split
-- statement:
--   The actual 196-instruction balanced oracle program halts on the pattern's intrinsic-level interval oracle within an explicit O(kh log m) bound, with at most as many oracle calls as steps. The very interval list and common level encoded in its word-level output give the proven run-end candidate bound and, for every edit occurrence, a common actual pattern/text token where the optimal edit cost splits exactly.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 6 and 7, Lemmas 6.1 and 7.14. Exact native balanced partition execution coupled to the real pattern run endpoints and optimal edit split.

import Definitions.hex_ba.hex_7c.Def_DynApproxIdx_Main_CommonParseSplit
import Definitions.hex_85.hex_17.Def_DynApproxIdx_Main_NativeSweep

namespace DynApproxIdx.Main

open PMEdits.Main

/-- The selected partition and layer are read from the exact output of the
196-instruction partition oracle machine. Both the split-set bound and the
common optimal split use those very output intervals and that output layer. -/
theorem native_pattern_split (P : List ℕ) (k alpha : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0 < k) (hm : k < P.length)
    (path : CompressionPath layer 0 ops) (start : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) :
    let lam := max 1 ops.length
    let f := patternLevelOracle P ops
    ∃ (T : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
      let out := oRun balancedOracleProgram ω k P.length lam f T
      Halted balancedOracleProgram out.1 ∧ out.2 ≤ T ∧
      T ≤ 30+(4*k+10)*(lam+1)*(120+12*Nat.clog 2 P.length)+10*(5*k*lam)+8*lam+12 ∧
      out.1.output=(qs.flatMap fun q => [1,q.1,q.2])++[0,I.length]++
        (I.flatMap fun q => [q.1,q.2])++[v] ∧
      IsBMRDOutput k P.length f I v ∧ I.length ≤ 5*k*lam ∧ v ≤ ops.length ∧
      (parseRuns (layer v)).length ≤ I.length*(2*ops.length+1) ∧
      (patternSplitNodes (layer v) alpha).card ≤ (5*k*lam*(2*ops.length+1)+1)*(2*alpha+1) ∧
      ∀ (X A B : List ℕ) (TL : ℕ → List ParseSymbol), ed P X ≤ k →
        CompressionPath TL 0 ops → TL 0=(A++X++B).map ParseSymbol.letter →
        ∃ (sym : ParseSymbol) (p q : ℕ), 0 < p ∧ p ≤ P.length ∧ 0 < q ∧ q ≤ X.length ∧
          LayerTokenEnd (layer v) sym p ∧ LayerTokenEnd (TL v) sym (A.length+q) ∧
          ed (frag P 0 p) (frag X 0 q)+ed (frag P p P.length) (frag X q X.length)=ed P X := by sorry

end DynApproxIdx.Main
