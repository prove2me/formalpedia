-- Prove2me | Theorems.hex_ce.hex_78.Thm_DynApproxIdx_Main_oracle_binary_pivot
-- name    : DynApproxIdx.Main.oracle_binary_pivot
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:55:04.20492+00:00
-- url     : https://prove2.me/theorems/ce786873-0582-5e6a-a967-15b10756fd7e
-- title:
--   A native binary search for the first endpoint reaching a monotone interval weight
-- statement:
--   A 15-instruction embedded word-RAM block finds the least endpoint reaching the threshold on a closed range of endpoints. With q oracle calls it takes exactly 12q+3 steps; q is at most the ceiling of the binary logarithm of the number of endpoints. It appends the precise sequence of valid oracle requests, returns the answer in both bound registers, leaves the input empty and preserves the coin cursor, constant registers and memory beyond its scratch registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 6.1, binary search for an interval split in balanced monotone range decomposition, Lemma 6.1.

import Definitions.hex_b8.hex_fd.Def_DynApproxIdx_Main_OraclePivot

namespace DynApproxIdx.Main

theorem oracle_binary_pivot {w : ℕ} (P : DynBrooks.Program) (ω : ℕ → BitVec w) (m : ℕ) (f : ℕ → ℕ → ℕ)
    (base done : ℕ) (block : ∀ i < 15, P[base+i]?=(pivotCode base done)[i]?)
    (st : DynBrooks.Config w) (cnt l lo hi v : ℕ)
    (pc : st.pc=base) (inp : st.input=[]) (zero : st.mem 0=0) (one : st.mem 1=1)
    (start : st.mem 2=BitVec.ofNat w l) (lower : st.mem 3=BitVec.ofNat w lo)
    (upper : st.mem 4=BitVec.ofNat w hi) (weight : st.mem 5=BitVec.ofNat w v)
    (hl : l < lo) (hb : lo ≤ hi) (hm : hi ≤ m) (hit : v ≤ f l hi)
    (mono : MonotoneOnIntervals m f)
    (cap : ∀ j, l < j → j ≤ m → 2*m+v+f l j+3 < 2^(w-1)) :
    ∃ (j : ℕ) (qs : List ℕ), lo ≤ j ∧ j ≤ hi ∧ v ≤ f l j ∧
      (∀ x, lo ≤ x → x < j → f l x < v) ∧ qs.length ≤ Nat.clog 2 (hi+1-lo) ∧
      (∀ x ∈ qs, lo ≤ x ∧ x < hi) ∧
      let res := (oStep P ω m f)^[12*qs.length+3] (st,cnt)
      res.1.pc=done ∧ res.1.input=[] ∧ res.2=cnt+qs.length ∧
      res.1.output=st.output++qs.flatMap (fun x => [1,l,x]) ∧ res.1.coinPos=st.coinPos ∧
      res.1.mem 0=st.mem 0 ∧ res.1.mem 1=st.mem 1 ∧ res.1.mem 2=st.mem 2 ∧
      res.1.mem 3=BitVec.ofNat w j ∧ res.1.mem 4=BitVec.ofNat w j ∧ res.1.mem 5=st.mem 5 ∧
      ∀ r, 9 ≤ r → res.1.mem r=st.mem r := by sorry

end DynApproxIdx.Main
