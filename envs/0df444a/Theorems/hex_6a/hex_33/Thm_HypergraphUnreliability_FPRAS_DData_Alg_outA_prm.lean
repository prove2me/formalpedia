-- Prove2me | Theorems.hex_6a.hex_33.Thm_HypergraphUnreliability_FPRAS_DData_Alg_outA_prm
-- name    : HypergraphUnreliability.FPRAS.DData.Alg.outA_prm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:04:25.184064+00:00
-- url     : https://prove2.me/theorems/6a33ba28-d09d-520d-98c7-8862f98ee884
-- title:
--   The clipped evaluator agrees with the sampler on large bounds
-- statement:
--   Let $d$ be plain data of an input with $n$ vertices, batch size $S$ and $\mathrm{sampleBits}$ bits per sample, let $c$ be a list of coins and $B$ a natural number. Suppose
--   1. $n\le B$, and
--   2. if $\mathrm{sampleBits}>0$ then $S\le B$.
--
--   Then the clipped evaluator with bound $B$ computes the output of the sampler on plain data, reading the bit stream $\omega(i)=c_i$ for $i<|c|$ and $\omega(i)=0$ otherwise:
--   $$\mathrm{outA}(\mathrm{prm}(d,B),c)=\hat u^{\mathrm{data}}(d,\omega).$$
--
--   Together with the polynomial running time of the evaluator, this shows that the deterministic phase of the sampler is polynomial time on encodings of genuine inputs, where $n$ and $S$ are bounded by the input length.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §§7.4–8 (the discrete sampler and its running time).

import Mathlib
import Definitions.hex_c7.hex_e9.Def_HypergraphUnreliability_FPRAS_DiscreteAlg

namespace HypergraphUnreliability.FPRAS

theorem DData.Alg.outA_prm (d : Parse.RawData) (B : ℕ) (coins : List Bool) (hn : d.1 ≤ B)
    (hS : 0 < DData.sampleBits d → DData.S d ≤ B) :
    DData.Alg.outA (DData.Alg.prm d B, coins) = DData.output d (fun i => coins.getD i false) := by sorry

end HypergraphUnreliability.FPRAS
