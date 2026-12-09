-- Prove2me | Theorems.hex_b2.hex_78.Thm_DynApproxIdx_Main_balanced_native_trace
-- name    : DynApproxIdx.Main.balanced_native_trace
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:21:28.722657+00:00
-- url     : https://prove2.me/theorems/b278ce1a-d822-5222-b3c1-559a33d7cc09
-- title:
--   Termination, output correctness, and total charge of the native bucket sweep
-- statement:
--   For each valid interval oracle and input $0<k<m$, $\lambda>0$, the sweep starting from $[0,m)$ has a finite trace to the output routine. At every boundary its live intervals partition the input and have their bucket weights. The final list in native reporting order has the first $k+1$ weights equal to the maximum and all weights in decreasing order. Its size $t$ and total transition charge $n$ satisfy
--
--   $$k<t\le5k\lambda,\qquad n\le(4k+10)(\lambda+1).$$
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, §6.1, pp. 22–23, Lemma 6.1 and Claim 6.2. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_85.hex_17.Def_DynApproxIdx_Main_NativeSweep

namespace DynApproxIdx.Main
open NativeSweep

theorem balanced_native_trace {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (inp : IsBMRDInput k m lam f) :
    ∃ v T H B n, let b := Cursor.report v T H B
      Trace k m lam f (initial m f) b n ∧ Good m lam f b.view ∧
      IsBMRDOutput k m f ((H++T)++descendingBuckets B v) v ∧
      ((H++T)++descendingBuckets B v).length ≤ 5*k*lam ∧ n ≤ (4*k+10)*(lam+1) := by sorry

end DynApproxIdx.Main
