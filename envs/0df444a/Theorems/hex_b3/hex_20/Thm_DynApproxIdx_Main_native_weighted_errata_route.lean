-- Prove2me | Theorems.hex_b3.hex_20.Thm_DynApproxIdx_Main_native_weighted_errata_route
-- name    : DynApproxIdx.Main.native_weighted_errata_route
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:05:47.512093+00:00
-- url     : https://prove2.me/theorems/b320b257-e5db-5983-8eb0-a8b9833ff290
-- title:
--   Native 18-instruction word-RAM lookup of a weighted errata route
-- statement:
--   An actual relocatable 18-instruction RAM program finds the index of the precomputed route for a numeric tag. Its immutable preorder image uses exactly eight words per weighted item plus four, and it takes at most 13 times the actual weighted search depth plus four instructions. Each intermediate state preserves input, output, coin position, and all memory outside six scratch addresses.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted-group dictionary dispatch on a word RAM.

import Definitions.hex_8b.hex_31.Def_DynApproxIdx_Main_NativeErrataRouting

namespace DynApproxIdx.Main
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.NativeErrataRouting DynBrooks

theorem native_weighted_errata_route (R : Program) (reg entry done : ℕ)
    (block : ∀ i<18,R[entry+i]?=(code reg entry done)[i]?)
    (xs : List Item) (pos : ∀ x∈xs,0<x.2) (b q w : ℕ) (ω : ℕ → BitVec w) (c : Config w)
    (word : 1<2^(w-1)) (keys : ∀ a∈xs,a.1<2^(w-1)) (qb : q<2^(w-1))
    (safe : reg+6≤b) (bound : b+(8*xs.length+4)<2^w)
    (start : c.pc=entry) (node : c.mem reg=BitVec.ofNat w b) (query : c.mem (reg+1)=BitVec.ofNat w q)
    (data : let tr := build (Nat.log 2 (mass xs)+1) xs; stored c.mem b (image b tr)) :
    let tr := build (Nat.log 2 (mass xs)+1) xs
    (image b tr).length=8*xs.length+4 ∧
    ∃ n≤13*(route q tr).steps+4, let dest := run R ω c n
      dest.pc=done ∧ dest.mem reg=BitVec.ofNat w (answer q b tr) ∧
      ((catalog b id tr).map Prod.snd)[((dest.mem reg).toNat-b)/4]?=some (route q tr) ∧
      (∀ j<n,¬IsCompleted R (run R ω c j)) ∧ ∀ j≤n, let v := run R ω c j
        v.input=c.input ∧ v.output=c.output ∧ v.coinPos=c.coinPos ∧
        ∀ i, i<reg ∨ reg+6 ≤ i → v.mem i=c.mem i := by sorry
end DynApproxIdx.Main
