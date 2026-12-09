-- Prove2me | Theorems.hex_c1.hex_49.Thm_DynApproxIdx_Main_edit_run_anchor_or_shift
-- name    : DynApproxIdx.Main.edit_run_anchor_or_shift
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:05:00.188412+00:00
-- url     : https://prove2.me/theorems/c149dca8-d922-58bf-a1db-46f2aa60a4a1
-- title:
--   Every balanced edit occurrence has a synchronized run anchor or a genuine rightward occurrence
-- statement:
--   Every actual balanced occurrence either has a synchronized optimum edit split at a prescribed pattern candidate and actual text run anchor, or admits another occurrence strictly less than one pattern length to its right, with no greater edit cost. This includes the mixed, nearby-defect case. The statement retains the original aligned blocks and their mark bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14, original lines 1498–1518 and 1583–1619. The full edit dichotomy for the original-text prefix/suffix version, including nearby defects.

import Definitions.hex_57.hex_ef.Def_DynApproxIdx_Main_NearbyParseDefects

namespace DynApproxIdx.Main

open PMEdits.Main

theorem edit_run_anchor_or_shift (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (cost : ed P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+ed P X)*(2*ops.length+1)+ed P X+13*k+2 ≤ alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let p:=PL v
      let t:=TL v
      let PS:=alignedDominants P ops p v 0 J
      let TS:=alignedDominants X ops t v A.length T
      let text:=A++X++B
      OrderedDominatingMarks P X A p t PS TS (alignedStiffenerMarks P ops v J T) ((I.length+ed P X)*(2*ops.length+1)+ed P X) ∧
      (StiffenerRunSplit P X A p t PS TS alpha ∨
        ∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          ed P (frag text start (start+X.length)) ≤ ed P X ∧ start∈Occ k P text) := by sorry

end DynApproxIdx.Main
