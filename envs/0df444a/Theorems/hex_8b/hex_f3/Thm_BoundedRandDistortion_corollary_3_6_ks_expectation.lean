-- Prove2me | Theorems.hex_8b.hex_f3.Thm_BoundedRandDistortion_corollary_3_6_ks_expectation
-- name    : BoundedRandDistortion.corollary_3_6_ks_expectation
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:17.308645+00:00
-- url     : https://prove2.me/theorems/8bf31c7d-5bbc-5fb9-bbc3-11f978a03465
-- title:
--   Corollary 3.6 — expected Kolmogorov-Smirnov deviation $d(q)\le\sqrt{\pi/(2q)}$
-- statement:
--   For every $q\ge1$: $d(q)=\mathbb E_{s_1,\dots,s_q\sim[0,1]}\big[\sup_{r\in[0,1]}|\hat F(r)-r|\big]\le\sqrt{\pi/(2q)}$.
--
--   Differences from the source:
--   - reading: q unrestricted → 1 ≤ q; reason: F̂ = (1/q)∑ 1[s_i ≤ r] needs at least one sample
--   - encoding: expectation over q i.i.d. uniform samples → lower Lebesgue integral of the nonnegative integrand over the unit cube [0,1]^q (volume 1), compared in ℝ≥0∞; reason: the cube carries the uniform product law; the lintegral of a nonnegative function is its expectation and never collapses to 0
-- source:
--   arXiv:2602.08871v2, Corollary 3.6, p. 15 (PDF 17)

import Definitions.hex_71.hex_19.Def_BoundedRandDistortion_ksDeviation

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Corollary 3.6 (PDF p. 17). For `q ≥ 1` uniform samples on `[0,1]`,
`d(q) = E[sup_{r∈[0,1]} |F̂(r) − r|] ≤ √(π/(2q))`. -/
theorem corollary_3_6_ks_expectation (q : ℕ) (hq : 1 ≤ q) :
    ksDeviation q ≤ ENNReal.ofReal (Real.sqrt (Real.pi / (2 * (q : ℝ)))) := by sorry

end BoundedRandDistortion
