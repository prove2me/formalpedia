-- Prove2me | Theorems.hex_6a.hex_c3.Thm_RedundancyFreeHam_section_3_algorithm
-- name    : RedundancyFreeHam.section_3_algorithm
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:22.686331+00:00
-- url     : https://prove2.me/theorems/6ac3240a-d6c2-56da-842a-fc99cb5a599e
-- title:
--   Section III: polynomial-time approximation of $\log Z$ for $\kappa=\beta^2d$ below an absolute threshold
-- statement:
--   There is an absolute constant $\kappa_0>0$ such that for every degree bound $d\ge1$ and every $0<\kappa<\kappa_0$ there is a deterministic polynomial-time algorithm with the following property. Given an anticommutation graph $G$ of maximum degree at most $d$ on $n$ vertices, rational couplings $|J_i|\le1$, a rational $\beta\ge0$ with $\beta^2d\le\kappa$, and an accuracy $\varepsilon=1/k$, it outputs a rational number within $\varepsilon$ of the free energy
--
--   $$F=\log Z,\qquad Z=\operatorname{tr}\exp[\beta H],$$
--
--   of the canonical realization $H=\sum_iJ_iO_i$ of $G$ (normalized trace). The running time is $O\bigl(n(n/\varepsilon)^{O(\log d/\log\kappa^{-1})}\bigr)$: there is an absolute constant $C$ such that the algorithm runs in time polynomial in the input length (and $1/\varepsilon$) of degree at most $C(1+\log d/\log\kappa^{-1})$; in particular it is polynomial for any fixed $d$ and $\kappa$.
--
--   Differences from the source:
--   - reading: an efficient algorithm to approximate the partition function, time polynomial in n and the error ε, for sufficiently small κ → for fixed d and κ < κ_0, a polynomial-time Turing machine on inputs (graph, rational couplings, rational β, ε = 1/k with k in unary) outputting F within additive ε; reason: the result has no label (pp. 2, 8); the partition function depends only on G and J (p. 2), and unary k makes time polynomial in 1/ε
--   - encoding: Z = tr(exp[βH]) (Section III) → normalized trace and +βH as printed; reason: as printed; additive error ε on log Z is the multiplicative e^{±ε} on Z
--   - reading: complexity O(n(n/ε)^{O(log d/log κ^{−1})}) (p. 8) → the time polynomial of the Turing machine has degree at most C(1 + log d/log κ^{−1}) for one absolute constant C (κ_0 and C chosen before d and κ); reason: the paper counts arithmetic operations; on a Turing machine with binary inputs the leading factor n, the cost of rational arithmetic and the case d = 1 (log d = 0) add a constant to the degree, which the term C·1 absorbs
-- source:
--   arXiv:2610.03697v1, Section III result (efficient classical algorithm for small κ), p. 2 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Section I, p. 2; Section III, pp. 4-8)

import Mathlib
import Definitions.hex_03.hex_5a.Def_RedundancyFreeHam_Polymer

open OAI.ContinuumCoulomb OAI.ContinuumCoulomb.BinaryEncoding

namespace RedundancyFreeHam

/-- **Efficient classical algorithm at small `κ`** (arXiv:2610.03697v1, Section I, p. 2, and
Section III, pp. 4–8). There is an absolute `κ_0 > 0` such that for every degree bound `d ≥ 1`
and every `0 < κ < κ_0` there is a polynomial-time algorithm which, given an anticommutation graph
of maximum degree at most `d` on `n` vertices, rational couplings `|J_i| ≤ 1`, a rational `β ≥ 0`
with `β²d ≤ κ`, and an accuracy `ε = 1/k` (`k` in unary), outputs a rational within `ε` of the
free energy `F = log Z`, `Z = tr exp[βH]` (normalized trace, canonical realization). The running
time is `O(n (n/ε)^{O(log d / log κ⁻¹)})` (p. 8): its time polynomial in the input length has
degree at most `C (1 + log d / log κ⁻¹)` for an absolute constant `C`. -/
theorem section_3_algorithm : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ d : ℕ, 1 ≤ d → ∀ κ : ℝ, 0 < κ → κ < κ₀ →
    ∃ f : PolymerInput → BinaryRational,
      (∃ h : Turing.TM2ComputableInPolyTime polymerCodec.encode binaryRationalCodec.encode f,
        (h.time.natDegree : ℝ) ≤ C * (1 + Real.log d / Real.log κ⁻¹)) ∧
      ∀ x : PolymerInput, PolymerValid d κ x →
        |(((f x).value : ℚ) : ℝ) - inputFreeEnergy x| ≤ 1 / (x.2.2.2 : ℝ) := by sorry

end RedundancyFreeHam
