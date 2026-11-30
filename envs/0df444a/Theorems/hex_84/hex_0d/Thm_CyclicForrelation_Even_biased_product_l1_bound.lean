-- Prove2me | Theorems.hex_84.hex_0d.Thm_CyclicForrelation_Even_biased_product_l1_bound
-- name    : CyclicForrelation.Even.biased_product_l1_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:14:55.969554+00:00
-- url     : https://prove2.me/theorems/840d0c2d-0d9f-5b8b-a85b-f242d3fecb91
-- title:
--   $\ell_1$ distance of biased sign products $\le 8\varepsilon\sqrt M$
-- statement:
--   Let $\iota$ be a finite set with $M=|\iota|$ elements and let $0\le 4\varepsilon\le1$. Let $p$ and $p'$ be the laws on $\{\pm1\}^\iota$ of independent signs with means $4\varepsilon$ and $-4\varepsilon$ respectively, i.e. $p(b)=\prod_i\frac{1+4\varepsilon b_i}{2}$ and $p'(b)=\prod_i\frac{1-4\varepsilon b_i}{2}$. Then
--   $$\sum_{b\in\{\pm1\}^\iota}|p(b)-p'(b)|\le 8\varepsilon\sqrt M,$$
--   i.e. $\mathrm{TV}(p,p')\le 4\varepsilon\sqrt M$.
--
--   This is the bound obtained from Cauchy–Schwarz and the Bhattacharyya coefficient $(1-16\varepsilon^2)^{M/2}$; it controls how much a test can learn about the hidden sign from $M$ biased observations.
--
--   **Formalization Note** Signs are encoded by Booleans via `signValue` (false is $+1$, true is $-1$).
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 12, the total-variation estimate preceding Eq. (16).

import Definitions.hex_65.hex_d1.Def_CyclicForrelation_Even_cyclicTrace

namespace CyclicForrelation.Even

/-- The total-variation estimate before Eq. (16): for M = |ι| independent signs with means
4ε and -4ε, the L1 distance of the two product laws is at most 8ε√M (so TV ≤ 4ε√M). -/
theorem biased_product_l1_bound {ι : Type} [Fintype ι] [DecidableEq ι] (ε : ℝ) (hε : 0 ≤ ε)
    (hε4 : 4 * ε ≤ 1) :
    ∑ b : ι → Bool, |(∏ i, (1 + 4 * ε * signValue (b i)) / 2) -
        ∏ i, (1 - 4 * ε * signValue (b i)) / 2| ≤
      8 * ε * Real.sqrt (Fintype.card ι : ℝ) := by sorry

end CyclicForrelation.Even
