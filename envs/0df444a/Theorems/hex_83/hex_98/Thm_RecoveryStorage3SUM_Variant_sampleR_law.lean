-- Prove2me | Theorems.hex_83.hex_98.Thm_RecoveryStorage3SUM_Variant_sampleR_law
-- name    : RecoveryStorage3SUM.Variant.sampleR_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:42.824493+00:00
-- url     : https://prove2.me/theorems/8398820f-7f1e-478b-ab38-b58ed3e85102
-- title:
--   A Fisher–Yates prefix is a uniform subset
-- statement:
--   Let $(a_1,\dots,a_n)$ be a list of distinct integers and $s\le n$. Run the first $s$ steps of the Fisher–Yates shuffle (step $t$ swaps position $t$ with a uniformly random position $\ge t$) and keep the first $s$ entries. The set of these entries is uniformly distributed over the $s$-subsets of $A=\{a_1,\dots,a_n\}$: for every $g$,
--
--   $$\mathbb E\bigl[g(R)\bigr]=\binom ns^{-1}\sum_{R\subseteq A,\ |R|=s}g(R).$$
--
--   This realizes the uniform sample $R$ of line 1 of Algorithm 1 with coin draws.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1 line 1, p.7

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[pure, Sampler counting]** A Fisher–Yates prefix of length `s` is a uniform `s`-subset. -/
theorem sampleR_law (as : List ℤ) (has : as.Nodup) (s : ℕ) (hs : s ≤ as.length)
    (g : Finset ℤ → ℝ) :
    (sampleR s as).expect (fun l => g l.toFinset) = unifAvg (sampleSpaceP as.toFinset s) g := by sorry

end RecoveryStorage3SUM.Variant
