-- Prove2me | Theorems.hex_81.hex_d5.Thm_PlanckThermal_chi_two_thirds
-- name    : PlanckThermal.chi_two_thirds
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:38.4732+00:00
-- url     : https://prove2.me/theorems/81d57646-e410-5cdf-90d2-1e36f98e545b
-- title:
--   Bound $\tilde\chi\ge\sqrt2/3$ whenever the ground-state probability is at most $2/3$
-- statement:
--   Let $\rho=\sum_ip_i|i\rangle\langle i|$ be a full-rank density matrix whose largest population $p_0$ (for a Gibbs state, the ground-state probability) satisfies $p_0\le2/3$. Then
--
--   1. some set $I$ of indices has $1/3\le\sum_{i\in I}p_i\le2/3$, and
--   2. $\tilde\chi(\rho)\ge\sqrt2/3\approx0.47$.
--
--   Differences from the source:
--   - reading: "therefore $\chi\ge\sqrt2/3$" → $\tilde\chi(\rho)\ge\sqrt2/3$; reason: Appendix D concerns $\tilde\chi$, and p. 3 states the same bound for $\tilde\chi$
--   - generalization: ground-state probability $p_0$ of a thermal state → largest population of any full-rank density matrix; reason: the ground-state population of a Gibbs state is its largest population
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Bound χ̃ ≥ √2/3 (Appendix D(i)), p. SM 7 (PDF p. 14)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Bound `χ̃ ≥ √2/3`** (Appendix D(i), p. SM 7). Let `ρ = Σᵢ pᵢ |i⟩⟨i|` be a full-rank density
matrix whose largest population (the ground-state probability `p₀` of a Gibbs state) is at most
`2/3`. Then (a) some coarse graining has `1/3 ≤ p* ≤ 2/3`, and (b) `χ̃(ρ) ≥ √2/3`. -/
theorem chi_two_thirds {d : Type} [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ)
    (hρ : IsDensity ρ) (hpos : ρ.PosDef) (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ)
    (p : d → ℝ) (hdiag : ρ = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ)
    (hp0 : ∀ i, p i ≤ 2 / 3) :
    (∃ I : Finset d, 1 / 3 ≤ ∑ i ∈ I, p i ∧ ∑ i ∈ I, p i ≤ 2 / 3) ∧
    Real.sqrt 2 / 3 ≤ chiTildeRho ρ := by sorry

end PlanckThermal
