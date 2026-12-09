-- Prove2me | Theorems.hex_8c.hex_25.Thm_DynApproxIdx_Main_balanced_native_execution
-- name    : DynApproxIdx.Main.balanced_native_execution
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:24:32.643215+00:00
-- url     : https://prove2.me/theorems/8c25854a-06f3-5b84-90c8-f53d1d2dec5a
-- title:
--   Instruction-level realization of a certified balanced bucket sweep
-- statement:
--   For any valid input, a charged trace from the initial bucket to the report routine can be realized by the uniform linked-list oracle RAM. Write $n$ for its abstract charge, $v$ for the final weight, and $L$ for the report list. At any word width $w\ge 6\lceil\log_2(m+\lambda+3)\rceil$, the program halts on every coin tape, emits the oracle-query triples and the exact encoded answer, and uses at most
--
--   $$30+n(120+12\lceil\log_2m\rceil)+10|L|+8v+12$$
--
--   instructions.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, §6.1, pp. 22–23, Lemma 6.1 and Claim 6.2. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_85.hex_17.Def_DynApproxIdx_Main_NativeSweep

namespace DynApproxIdx.Main
open NativeSweep BalancedRefinement

theorem balanced_native_execution (k m lam : ℕ) (f : ℕ → ℕ → ℕ) (input : IsBMRDInput k m lam f)
    (w : ℕ) (width : 6*Nat.clog 2 (m+lam+3) ≤ w) (ω : ℕ → BitVec w)
    (v : ℕ) (T H : List Seg) (B : Bins) (n : ℕ)
    (trace : Trace k m lam f (initial m f) (.report v T H B) n)
    (good : Good m lam f (Cursor.report v T H B).view) :
    let L := H ++ T ++ descendingBuckets B v
    ∃ (t : ℕ) (qs : List Seg), t ≤ 30+n*(120+12*Nat.clog 2 m)+(10*L.length+8*v+12) ∧
      Halted balancedOracleProgram (oRun balancedOracleProgram ω k m lam f t).1 ∧
      (oRun balancedOracleProgram ω k m lam f t).1.output =
        (qs.flatMap fun q => [1,q.1,q.2]) ++ [0,L.length] ++ (L.flatMap fun I => [I.1,I.2]) ++ [v] := by sorry

end DynApproxIdx.Main
