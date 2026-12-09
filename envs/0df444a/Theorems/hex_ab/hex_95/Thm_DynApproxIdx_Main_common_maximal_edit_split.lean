-- Prove2me | Theorems.hex_ab.hex_95.Thm_DynApproxIdx_Main_common_maximal_edit_split
-- name    : DynApproxIdx.Main.common_maximal_edit_split
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:45:13.575296+00:00
-- url     : https://prove2.me/theorems/ab955a9e-1e22-5d93-a474-715b9f310370
-- title:
--   A matching maximal-level token gives an exact edit-cost split in both enclosing parses
-- statement:
--   For every occurrence within edit budget k and every balanced partition for the actual fragment-level oracle, at least one of the highest-level pattern blocks occurs exactly along an optimal edit alignment. There is a common token in the actual pattern layer and full-text layer at that level, ending at corresponding positive offsets inside these blocks, such that splitting both words at those ends preserves the full optimal edit cost. Arbitrary text before and after the occurrence is included.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, construction of a stiffener solution in Lemma 7.14, original lines 1498–1516 and 1556–1559, pp. 37–38. An actual maximum-level aligned node and lossless edit-cost split.

import Definitions.hex_ba.hex_7c.Def_DynApproxIdx_Main_CommonParseSplit

namespace DynApproxIdx.Main

open PMEdits.Main

/-- At least one of the maximum-level balanced blocks is exact on an optimal
alignment. Its context-independent representation supplies matching actual
tokens in the pattern and in the containing text, whose right endpoints split
the optimal edit cost without loss. -/
theorem common_maximal_edit_split (P X A B : List ℕ) (k v : ℕ) (I : List (ℕ × ℕ))
    (ops : List FragmentPass) (PL TL : ℕ → List ParseSymbol)
    (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (cost : ed P X ≤ k)
    (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter) :
    ∃ (sym : ParseSymbol) (l r l' r' p q : ℕ),
      (l,r)∈I ∧ patternLevelOracle P ops l r=v ∧
      l < p ∧ p ≤ r ∧ r ≤ P.length ∧ l' < q ∧ q ≤ r' ∧ r' ≤ X.length ∧
      frag P l r=frag X l' r' ∧ p-l=q-l' ∧
      LayerTokenEnd (PL v) sym p ∧ LayerTokenEnd (TL v) sym (A.length+q) ∧
      ed (frag P 0 p) (frag X 0 q) + ed (frag P p P.length) (frag X q X.length)=ed P X := by sorry

end DynApproxIdx.Main
