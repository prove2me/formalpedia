-- Prove2me | Theorems.hex_93.hex_13.Thm_ThreeSumFuture_sparse_target_threshold_certificate
-- name    : ThreeSumFuture.sparse_target_threshold_certificate
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:10:47.882552+00:00
-- url     : https://prove2.me/theorems/93135e35-6189-5ded-b9d7-7ec0d950f850
-- title:
--   A six-term exponent certificate for sparse targets in the ternary 3SUM cache
-- statement:
--   Consider the six exponents in Wang’s ternary 3SUM cache analysis, which charge the cache, requested rows, source enumeration, field, unweighted rows, and input scan. Suppose the target count is at most \(n^{1-\delta}\), with \(0\le\delta\le1\). Use the registered weights 512 and 1025. Keep Wang’s distribution and two tilts, decrease the cut slope by \(33.66\delta\), and increase the complementary drop slope by \(33.66\delta\). The slopes satisfy the base-layer and total-cost constraints. In the six-term exponent calculation, apply the factor \(n^{-\delta}\) to the query term and keep the four threshold-independent terms at their full-size bounds. Every term is strictly below
--   \[
--   \max\{1.92027941054-0.397\delta,\ 7/4\}.
--   \]
--   In particular the six terms are below \(1.92024\) for \(\delta=10^{-4}\) and below \(1.920279408184\) for \(\delta=10^{-8}\). To obtain a general 3SUM time bound from this calculation one would still need to produce the sparse target list in time and bound the remaining work of the retuned program.
-- source:
--   Jionghan Wang introduced the six-term weighted-cache ledger and fixed ternary parameters. This theorem uses the 512 and 1025 digit costs from the Prove2Me registry. The one-parameter sparse-target threshold schedule and certified slope are contributed here. The underlying algorithm is described at https://github.com/Wang-jiong-han/3sum-weighted-cache.

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_5e.hex_37.Def_Submission_Weighted_Parameters

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem ThreeSumFuture.sparse_target_threshold_certificate (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1) :
    (0 < WeightedCacheParameters.dropSlope+33.66*δ ∧
      1025*(WeightedCacheParameters.alpha1+2*WeightedCacheParameters.alpha2) <
        2*(WeightedCacheParameters.cutSlope-33.66*δ) ∧
      (WeightedCacheParameters.cutSlope-33.66*δ)+(WeightedCacheParameters.dropSlope+33.66*δ) =
        512*WeightedCacheParameters.pi1+1025*WeightedCacheParameters.pi2) ∧
    (let B := Real.log WeightedCacheParameters.bankArg -
       (WeightedCacheParameters.cutSlope-33.66*δ)*Real.log WeightedCacheParameters.yRoot
     let Qc := WeightedCacheParameters.pi1*Real.log WeightedCacheParameters.queryArg1 +
       WeightedCacheParameters.pi2*Real.log WeightedCacheParameters.queryArg2 -
       (WeightedCacheParameters.dropSlope+33.66*δ)*Real.log WeightedCacheParameters.zRoot
     let h := WeightedCacheParameters.Hn
     let g := WeightedCacheParameters.Gn
     ∀ e∈([2*B/h,((2-δ)*h-g+2*Qc)/h,2*WeightedCacheParameters.An/h,
       (h+g)/h,(2*h-g)/h,1] : List ℝ),
       e < max (1.92027941054-(397/1000)*δ) (7/4)) := by sorry
