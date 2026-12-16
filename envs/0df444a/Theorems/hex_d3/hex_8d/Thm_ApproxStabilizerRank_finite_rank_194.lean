-- Prove2me | Theorems.hex_d3.hex_8d.Thm_ApproxStabilizerRank_finite_rank_194
-- name    : ApproxStabilizerRank.finite_rank_194
-- status  : Proved
-- author  : @wdaochen
-- created : 2026-12-16T00:01:01.808798+00:00
-- url     : https://prove2.me/theorems/d38dfc72-174a-54a4-b280-093bf691d17c
-- title:
--   The $1/194$ bound through $2205$ qubits and a stabilizer extent criterion
-- statement:
--   Let $n\geq0$, $0\leq\delta<1$, and let $\psi$ be any complex vector satisfying
--
--   $$
--   \|\psi-T_n\|_2\leq\delta,\qquad
--   T_n=\left(\frac{|0\rangle+e^{i\pi/4}|1\rangle}{\sqrt 2}\right)^{\otimes n}.
--   $$
--
--   Write $r=\chi(\psi)$ for stabilizer rank, $\xi(\psi)$ for stabilizer extent (the square of the infimum of the sum of coefficient magnitudes), and $f=(1+1/\sqrt2)/2$. The stabilizers may be entangled, and the coefficients are unrestricted.
--
--   1. For every $n$, one has
--
--   $$
--   1-\delta^2\leq f^n(2^r-1).
--   $$
--
--   For every integer $2\leq j\leq r$ one also has
--
--   $$
--   1-\delta^2\leq f^n(2r)^{4j}\big(2^{\lfloor r/j\rfloor+1}-1\big).
--   $$
--
--   2. If $n\leq2205$ or $r\leq2639$, then
--
--   $$
--   \chi(\psi)\geq (1-\delta^2)2^{n/194}.
--   $$
--
--   The same conclusion holds for any $n,r$ for which
--
--   $$
--   \xi(\psi)^{16}\leq r^{709}\|\psi\|_2^{32}.
--   $$
--
--   This gives a finite range of Proposition 37 without any planar spectral assumptions. The extent criterion also describes a necessary property of a possible violation outside that range.
-- source:
--   Finite-range consequence for Proposition 37 of Lower bounds on approximate stabilizer rank for T states, working draft of 15 December 2026, §9 (https://prove2.me/theorems/b2dadbb8-c708-556a-97d6-a8bce0dc3ef1). The first two inequalities specialize Sinha and Lovitz, https://arxiv.org/abs/2610.06819v1, Lemma 2.13 (p. 9, eq. 2.7) and Theorem 3.5 (p. 13, eq. 3.4). The numerical cutoffs and extent criterion are derived here using their Lemmas 3.3 and 3.4 (pp. 12–13) with varying cluster sizes. They are not claims of those authors.

import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms
open StabilizerRank StabExtentRank
open scoped BigOperators

namespace ApproxStabilizerRank

theorem finite_rank_194 (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (h₁ : δ < 1)
    (ψ : QState n)
    (hψ : (∑ x : Bits n, ‖ψ x -
        (∏ j : Fin n, ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
                         else (1 : ℂ)) / (Real.sqrt 2 : ℂ)))‖ ^ 2) ≤ δ ^ 2) :
    let r := stabRank ψ
    let f := ((1 : ℝ) + Real.sqrt 2 / 2) / 2
    (1 - δ ^ 2 ≤ f ^ n * ((2 : ℝ) ^ r - 1)) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ r →
      1 - δ ^ 2 ≤ f ^ n * ((2 * (r : ℝ)) ^ (4 * j) * ((2 : ℝ) ^ (r / j + 1) - 1))) ∧
    ((n ≤ 2205 ∨ r ≤ 2639 ∨ extent ψ ^ 16 ≤ (r : ℝ) ^ 709 * normSq ψ ^ 16) →
      (1 - δ ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 194) ≤ (r : ℝ)) := by sorry

end ApproxStabilizerRank
