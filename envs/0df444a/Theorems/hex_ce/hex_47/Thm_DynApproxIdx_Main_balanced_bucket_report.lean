-- Prove2me | Theorems.hex_ce.hex_47.Thm_DynApproxIdx_Main_balanced_bucket_report
-- name    : DynApproxIdx.Main.balanced_bucket_report
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:04:49.963915+00:00
-- url     : https://prove2.me/theorems/ce473eba-f884-5808-9608-b2a4a1a9cd74
-- title:
--   Exact output and instruction count of the linked-bucket reporting routine
-- statement:
--   Starting at the report entry of the concrete 196-instruction oracle RAM, assume the two active linked lists and all lower weight buckets represent the given intervals in memory and the total size register is accurate. The machine appends the answer marker, interval count, endpoints in decreasing bucket order and the saved highest weight. For t intervals and highest weight v it reaches halt in exactly 10t+8v+12 instructions, without any further oracle calls or coin draws.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 6.1, Lemma 6.1, implementation of balanced monotone range decomposition on the published oracle RAM.

import Definitions.hex_3e.hex_63.Def_DynApproxIdx_Main_BalancedOracleProgram

namespace DynApproxIdx.Main

theorem balanced_bucket_report {w m : ℕ} (f : ℕ → ℕ → ℕ) (ω : ℕ → BitVec w) (c : DynBrooks.Config w) (cnt R N B v : ℕ)
    (held active : List (ℕ × ℕ)) (F : ℕ → List (ℕ × ℕ)) (pc : c.pc=163)
    (zero : (c.mem 0).toNat=0) (one : (c.mem 1).toNat=1)
    (rc : (c.mem 17).toNat=R) (nc : (c.mem 18).toNat=N) (bc : (c.mem 20).toNat=B)
    (value : (c.mem 12).toNat=v)
    (rbase : 32 ≤ R) (nbase : 32 ≤ N) (bbase : 32 ≤ B)
    (capR : R+m < 2^(w-1)) (capN : N+m < 2^(w-1)) (capB : B+v < 2^(w-1))
    (hheld : BucketChain (fun i => (c.mem i).toNat) R N m (c.mem 14).toNat held)
    (hactive : BucketChain (fun i => (c.mem i).toNat) R N m (c.mem 13).toNat active)
    (hb : ∀ a < v, BucketChain (fun i => (c.mem i).toNat) R N m (c.mem (B+a)).toNat (F a))
    (size : (c.mem 16).toNat=(held++active++descendingBuckets F v).length) :
    let I := held++active++descendingBuckets F v
    let T := 10*I.length+8*v+12
    let res := (oStep balancedOracleProgram ω m f)^[T] (c,cnt)
    Halted balancedOracleProgram res.1 ∧ res.2=cnt ∧ res.1.input=c.input ∧ res.1.coinPos=c.coinPos ∧
      res.1.output=c.output++[0,I.length]++(I.flatMap fun x => [x.1,x.2])++[v] := by sorry

end DynApproxIdx.Main
