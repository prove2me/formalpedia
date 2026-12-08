-- Prove2me | Theorems.hex_6c.hex_59.Thm_UntelegraphableEnc_corollary_13
-- name    : UntelegraphableEnc.corollary_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:52.867426+00:00
-- url     : https://prove2.me/theorems/6c5977da-ad6c-510b-926a-b454c8d1a455
-- title:
--   Corollary 13 — c_{1→1}(Q_{r,2}|A) = 1/2 + 1/√(2πd) + O(1/d^{3/2})
-- statement:
--   **Corollary 13.** For the attack $\mathcal A$ of Proposition 11 and $d=2r$,
--   $$c_{1\to1}(\mathcal Q_{r,2}|\mathcal A)=\frac12+\frac1{\sqrt{2\pi d}}+O\Big(\frac1{d^{3/2}}\Big):$$
--   there is a constant $C$ such that $\big|c_{1\to1}(\mathcal Q_{r,2}|\mathcal A)-\frac12-\frac1{\sqrt{2\pi d}}\big|\le\frac C{d^{3/2}}$ for every $r\ge1$.
--
--   Differences from the source:
--   - reading: $O(\cdot)$ / $\Omega(\cdot)$ (never defined in the paper) → one existential constant, quantified before all parameters (uniform in them); an $O(\cdot)$ inside a lower bound is an error term bounded below by $-C$ times its argument; reason: the only reading under which a bound with an error term is non-vacuous and uniform, as the proofs (explicit Stirling bounds) give
--   - encoding: $d$ → $2r$; reason: $d=\dim\mathbb C^{2r}$ for $\mathcal Q_{r,2}$
--   - encoding: $r,n\in\mathbb N$ → $r\ge1$; reason: $\sigma_i=\frac1r\sum_j|j\rangle\langle j|$ is undefined at $r=0$; only an undefined case is excluded
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Corollary 13, p. 27

import Mathlib
import Definitions.hex_b0.hex_61.Def_UntelegraphableEnc_Attacks

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Corollary 13** (arXiv:2510.00903v1, Corollary 13, p. 27).
`c_{1→1}(Q_{r,2}|A) = 1/2 + 1/√(2πd) + O(1/d^{3/2})`, with `A` the attack of Proposition 11 and
`d = 2r`; the `O(·)` is one constant `C` uniform in `r ≥ 1`. -/
theorem corollary_13 : ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
    |cloningProb (pairwiseAttack r 2 0 1) - 1 / 2 - 1 / Real.sqrt (2 * Real.pi * (2 * r : ℝ))| ≤
      C / (2 * r : ℝ) ^ (3 / 2 : ℝ) := by sorry

end UntelegraphableEnc
