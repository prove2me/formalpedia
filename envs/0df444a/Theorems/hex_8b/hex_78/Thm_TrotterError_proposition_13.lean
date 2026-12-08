-- Prove2me | Theorems.hex_8b.hex_78.Thm_TrotterError_proposition_13
-- name    : TrotterError.proposition_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:05.949156+00:00
-- url     : https://prove2.me/theorems/8b78402c-e512-5854-a5e1-fcc3b7903053
-- title:
--   Proposition 13 — local observables: ‖e^{itH}Ae^{−itH} − e^{itH_lc}Ae^{−itH_lc}‖ = O(t(x₀+rΓℓ)^{d−1}(ℓ^{−(α−d−1)} + ℓt^p/r^p))
-- statement:
--   Let $d\ge1$, $\alpha>2d$, $p\ge0$, $\Upsilon\ge1$, $\Gamma=\Upsilon+1$, $x_0\ge0$, and suppose there is an $\Upsilon$-stage product formula with $|a|\le1$ whose permutations obey (85) and which is of order $p$ for every family $H_1,\dots,H_\Gamma$ whose even-indexed summands commute pairwise and whose odd-indexed summands commute pairwise. Then there is $C\ge0$ such that for every finite $\Lambda\subseteq\mathbb Z^d$, power-law Hamiltonian $H$ on $\Lambda$ with exponent $\alpha$, observable $A$ acting only on a set $S(A)$ of sites with $\|i\|_2\le x_0$, $t\ge0$ and integers $r,\ell\ge1$: with $H_{\rm lc}$ the sum of the terms $H_{ij}$ with both sites within distance $r\Gamma\ell$ of $S(A)$, every such site lies in the ball of radius $x_0+r\Gamma\ell$, and
--   $$\big\|e^{itH}Ae^{-itH}-e^{itH_{\rm lc}}Ae^{-itH_{\rm lc}}\big\|\le C\|A\|\,t\,(x_0+r\Gamma\ell)^{d-1}\Big(\frac1{\ell^{\alpha-d-1}}+\frac{\ell t^p}{r^p}\Big).$$
--
--   Differences from the source:
--   - reading: H_lc, the Hamiltonian 'whose terms have distance at most rΓℓ to the local observable A' (p. 30, Figure 2) → H_lc = Σ of the H_ij with dist(i, S(A)) ≤ rΓℓ and dist(j, S(A)) ≤ rΓℓ; reason: H_lc is defined only in words; this is the reading fixed in the mission plan
--   - reading: 'construct H_lc using pth-order Υ-stage product formulas S_trunc, S_reduce, S_lc' with the ordering (85) → hypothesis: an Υ-stage formula with |a| ≤ 1 and permutations (85) that is of order p for every family whose even-indexed and odd-indexed summands commute among themselves (`EvenOddCommuting`); reason: the construction applies such a formula to the shell summands, which have exactly this commutation structure (p. 28); Suzuki's formulas grouped as two summands provide it for p = 2k, Υ = 2·5^{k−1} (p. 29), the Lie-Trotter formula for p = Υ = 1
--   - reading: O(·) with x₀ and Γ = Υ + 1 constant → one constant C depending on (d, α, p, Υ, x₀) and the formula hypothesis, uniform in Λ, H, A, t ≥ 0, r, ℓ ≥ 1; reason: the paper's 'constant radius x₀' and 'Γ = Υ + 1 is constant'
--   - encoding: bound without ‖A‖ (‖A‖ = O(1), p. 30) → factor ‖A‖ on the right; reason: the left side is linear in A, so the bound is homogeneous; the paper normalizes ‖A‖ = O(1)
--   - reading: A with support enclosed in a d-dimensional ball of radius x₀ → A acts nontrivially only on a set S(A) of sites with ‖i‖₂ ≤ x₀; H_lc is built from S(A); reason: the support of A and the ball it lies in
--   - generalization: Λ ⊆ R^d a d-dimensional square lattice of n qubits → Λ any finite subset of ℤ^d (one qubit per site); reason: a finite square lattice is such a set; the statement is required for each of them
--   - reading: power-law Hamiltonian H = Σ_{i,j} H_ij with H_ij acting on qubits i, j and ‖H_ij‖ bounded by (228) → `PowerLawHam`: H_ij supported on {i, j}, ‖H_ii‖ ≤ 1, ‖H_ij‖ ≤ ‖i − j‖₂^{−α}, and H_ij† = H_ji; reason: H is a Hamiltonian (Sections 4.2, Appendix H); pairing the terms makes H and every symmetric part of it Hermitian; any Hermitian H of this form can be rewritten with H'_ij = (H_ij + H_ji†)/2, which satisfies the same bounds
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Proposition 13, p. 30

import Definitions.hex_fe.hex_e9.Def_TrotterError_PowerLaw

open scoped Matrix.Norms.L2Operator

namespace TrotterError

open ProductFormula

/-- **Proposition 13** (Product-formula decomposition of evolutions of local observables),
arXiv:1912.08854v3, p. 30. Let `d ≥ 1`, `α > 2d`, `p ∈ ℕ`, `Υ ≥ 1`, `Γ = Υ + 1`, `x₀ ≥ 0`, and
suppose there is a `p`th-order `Υ`-stage product formula with coefficients `|a| ≤ 1` whose stage
orderings satisfy the even-odd constraint (85) (it is of order `p` for every family
`H_1, …, H_Γ` in which the even-indexed and the odd-indexed summands commute among themselves, the
structure of the shell decomposition used to build `S_trunc`, `S_reduce`, `S_lc`). Then there is a
constant `C` such that for every finite lattice `Λ ⊆ ℤ^d`, power-law Hamiltonian `H` on `Λ` with
exponent `α`, observable `A` supported on a set `S(A)` inside the ball of radius `x₀` about the
origin, `t ≥ 0`, and integers `r, ℓ ≥ 1`, the Hamiltonian `H_lc` of the terms of `H` within
distance `rΓℓ` of `S(A)` is supported in the ball of radius `x₀ + rΓℓ`, and
`‖e^{itH} A e^{−itH} − e^{itH_lc} A e^{−itH_lc}‖ ≤ C ‖A‖ t (x₀ + rΓℓ)^{d−1} (1/ℓ^{α−d−1} + ℓ t^p / r^p)`
(91). -/
theorem proposition_13 (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 2 * (d : ℝ) < α) (p Υ : ℕ)
    (hΥ : 1 ≤ Υ) (x₀ : ℝ) (hx₀ : 0 ≤ x₀)
    (hF : ∃ F : ProductFormula Υ (Υ + 1), F.CoeffBounded ∧ IsEvenOddOrdered F ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Fin (Υ + 1) → Op ι),
        EvenOddCommuting H → F.IsOrder p H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Hm : PowerLawHam Λ α) (SA : Finset Λ)
      (A : QOp Λ), SupportedOn (SA : Set Λ) A → (∀ i ∈ SA, l2 (i : Fin d → ℤ) ≤ x₀) →
      ∀ t : ℝ, 0 ≤ t → ∀ r ℓ : ℕ, 1 ≤ r → 1 ≤ ℓ →
        (∀ i ∈ ballAround SA ((r : ℝ) * (Υ + 1) * ℓ),
            l2 (i : Fin d → ℤ) ≤ x₀ + (r : ℝ) * (Υ + 1) * ℓ) ∧
        ‖NormedSpace.exp (((t : ℂ) * Complex.I) • Hm.H) * A *
              NormedSpace.exp ((-((t : ℂ) * Complex.I)) • Hm.H) -
            NormedSpace.exp (((t : ℂ) * Complex.I) • Hm.Hlc SA ((r : ℝ) * (Υ + 1) * ℓ)) * A *
              NormedSpace.exp ((-((t : ℂ) * Complex.I)) • Hm.Hlc SA ((r : ℝ) * (Υ + 1) * ℓ))‖ ≤
          C * ‖A‖ * t * (x₀ + (r : ℝ) * (Υ + 1) * ℓ) ^ (d - 1) *
            (1 / (ℓ : ℝ) ^ (α - d - 1) + ℓ * t ^ p / (r : ℝ) ^ p) := by sorry

end TrotterError
