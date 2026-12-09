-- Prove2me | Theorems.hex_90.hex_36.Thm_DynApproxIdx_Main_native_rectangle_anchor_trace
-- name    : DynApproxIdx.Main.native_rectangle_anchor_trace
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:34:58.577413+00:00
-- url     : https://prove2.me/theorems/903663f2-ec2f-5fd3-833c-e22e5c954312
-- title:
--   Native pattern partition and actual two-sided lookups give a complete hard-query trace
-- statement:
--   For all four query types, the native pattern-partition program selects boundedly many slots that serve every compatible text. Their actual range-query hits give a sound, complete trace, including the isolated-right cover property, exact recovery without duplicates, record and output-sensitive work bounds, and correctness for any permitted one-answer or reporting result.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 7, 8 and 9, in particular the local two-sided anchor lookups, their O(k)-size windows and isolated-right marked-block reporting.

import Definitions.hex_bc.hex_80.Def_DynApproxIdx_Main_RectangleAnchorTrace

namespace DynApproxIdx.Main

open PMEdits.Main DynApproxIdx.Main.AnchorRect

theorem native_rectangle_anchor_trace (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0<k) (hm : k<P.length)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) (κ : QKind) :
    let lam:=max 1 ops.length
    let cap:=5*k*lam
    let beta:=(cap+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=cap*(2*ops.length+1)+2*beta
    ∃ (steps : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
      PatternRun P k ops layer alpha ω steps qs I v ∧
      ∀ (T : List ℕ) (TL : ℕ → List ParseSymbol), CompressionPath TL 0 ops →
        TL 0=T.map ParseSymbol.letter → (TL ops.length).length≤1 →
        Result κ k P T (AnchorRect.trace κ k v P T (layer v) (TL v) alpha reach) := by sorry

end DynApproxIdx.Main
