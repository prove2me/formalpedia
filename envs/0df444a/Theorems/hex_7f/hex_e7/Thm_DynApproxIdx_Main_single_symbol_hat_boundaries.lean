-- Prove2me | Theorems.hex_7f.hex_e7.Thm_DynApproxIdx_Main_single_symbol_hat_boundaries
-- name    : DynApproxIdx.Main.single_symbol_hat_boundaries
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:36:56.340882+00:00
-- url     : https://prove2.me/theorems/7fe79e48-fdb4-53d1-892f-3150890a2a32
-- title:
--   Single-symbol boundary dichotomy for the complete text occurrence hat
-- statement:
--   For every balanced partition of a genuinely edited query, either a synchronized optimal split has its pattern node in the specified candidate set and its text node near a real run boundary, or the two nonempty dominating sets share one symbol shorter than the pattern. In the latter case the text hat is followed by that symbol and is either entirely uniform or begins and ends with alpha copies.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14 and Claim 7.17, pp. 38–39, original lines 1556–1577. The single-dominating-symbol boundary dichotomy in the full parse.

import Definitions.hex_4e.hex_7d.Def_DynApproxIdx_Main_SingleSymbolHat

namespace DynApproxIdx.Main

open PMEdits.Main

theorem single_symbol_hat_boundaries (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (cost : ed P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+ed P X)*(2*ops.length+1)+ed P X < alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let PS := alignedDominants P ops (PL v) v 0 J
      let TS := alignedDominants X ops (TL v) v A.length T
      PS.Nonempty ∧ TS.Nonempty ∧
      (StiffenerRunSplit P X A (PL v) (TL v) PS TS alpha ∨
        ∃ x : ParseSymbol, 0<x.spell.length ∧ x.spell.length<P.length ∧
          (∀ i∈PS, (PL v)[i]?=some x) ∧ (∀ i∈TS, (TL v)[i]?=some x) ∧
          SingleSymbolHatEnds (TL v) A.length X.length alpha x) := by sorry

end DynApproxIdx.Main
