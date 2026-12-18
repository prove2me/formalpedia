-- Prove2me | Theorems.hex_56.hex_fc.Thm_QObliqueEig_proposition_7
-- name    : QObliqueEig.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:25.295982+00:00
-- url     : https://prove2.me/theorems/56fcb3b4-399d-52ed-9f45-a5137b5cf567
-- title:
--   Proposition 7 — resolvent norm bound α_res ≤ 2c‖Π_in‖/δ and its numerical-range and diagonalizable instances (corrected: Π_in ≠ 0)
-- statement:
--   Let $A$ be a square matrix with no eigenvalue on the unit circle, Riesz projector $\Pi_{\rm in}\neq0$ (37), and compressions $A_{\rm in}$, $A_{\rm out}$ on $\mathcal H_{\rm in}$, $\mathcal H_{\rm out}$. Then for every $\theta$:
--   (52) if $A_{\rm in}$ and $A_{\rm out}^{-1}$ admit spectral sets with constant $c\ge1$ and gap $0<\delta<1$ (51), $\|(I-e^{-i\theta}A)^{-1}\|\le 2c\|\Pi_{\rm in}\|/\delta$;
--   (53) under (47) with $0<\delta_{\rm num}<1$, $\|(I-e^{-i\theta}A)^{-1}\|\le 2(1+\sqrt2)\|\Pi_{\rm in}\|/\delta_{\rm num}$;
--   (54) if $A_{\rm in}$, $A_{\rm out}$ are diagonalizable with per-block eigenbasis condition numbers at most $\kappa_V$ and $0<\delta_{\rm eig}\le\min_{\lambda}||\lambda|-1|$ (48), $\|(I-e^{-i\theta}A)^{-1}\|\le 2\kappa_V\|\Pi_{\rm in}\|/\delta_{\rm eig}$.
--
--   Differences from the source:
--   - correction: no condition on Π_in → Π_in ≠ 0 (Spec_in(A) ≠ ∅); reason: the proof uses ‖Π_out‖ = ‖Π_in‖ (Lemma 8), which needs Π_in ≠ 0; counterexample to the printed claim: N = 1, A = (2): Π_in = 0, K_in = ∅, K_out = {1/2} is a spectral set of A_out⁻¹ = (1/2) with c = 1, δ = 1/2 (also W = {1/2}, δ_num = 1/2; κ_V = 1, δ_eig = 1), yet α_res = max_θ |1 − 2e^{−iθ}|⁻¹ = 1 > 0 = the printed bounds; excluded case: A has no eigenvalue inside the unit disk (Π_in = 0)
--   - reading: A has no eigenvalue on the unit circle (standing in Appendices A.2 and B) → hypothesis NoUnitEig A; reason: needed for Π_in (37), the resolvents and S_m to be defined; it is the standing assumption of the sections
--   - encoding: α_res = max_{θ∈[0,2π)} ‖(I − e^{−iθ}A)⁻¹‖ ≤ B → ∀ θ : ℝ, ‖(I − e^{−iθ}A)⁻¹‖ ≤ B; reason: same statement (2π-periodic)
--   - encoding: spectra, numerical ranges and spectral sets of a compression A_in = AΠ_in (A_out, A_out⁻¹) → the same notions for the restriction of A to H_in = Im Π_in (H_out = Im(I − Π_in)) with the inherited inner product (inRestr, outRestr, outRestrInv = Ring.inverse of the restriction); reason: the convention stated on p. 22 after (51); the restriction to H_out is invertible, so Ring.inverse is the inverse
--   - encoding: Definition 1 requires c ≥ 1 of a spectral set → IsSpectralSet omits c ≥ 1, and the theorem assumes 1 ≤ c; reason: same instances
--   - encoding: κ_V = max(‖V_in‖‖V_in⁻¹‖, ‖V_out‖‖V_out⁻¹‖) and δ_eig = min_λ ||λ| − 1| (48) → BlocksDiag A Π κ (eigenbasis matrices V_in, V_out with both condition numbers ≤ κ) and EigGapLB A δe (0 < δe ≤ ||λ| − 1| for every eigenvalue); reason: taking κ := κ_V and δe := δ_eig gives the source; for algorithms these are the known bounds of p. 20
-- source:
--   arXiv:2609.40254v1, Proposition 7, p. 22

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Proposition 7** (Resolvent norm bound; arXiv:2609.40254v1, p. 22), corrected: stated for
`Π_in ≠ 0`. Let `A` be a square matrix with no eigenvalue on the unit circle, Riesz projector
`Π_in` (37) and compressions `A_in = AΠ_in`, `A_out = AΠ_out` (restricted to `H_in`, `H_out`).
For every `θ` (so for `α_res = max_θ ‖(I − e^{−iθ}A)⁻¹‖`):
* (52) if `A_in` and `A_out⁻¹` admit spectral sets with constant `c ≥ 1` and gap `0 < δ < 1` (51),
  then `‖(I − e^{−iθ}A)⁻¹‖ ≤ 2c‖Π_in‖/δ`;
* (53) under the numerical-range assumption (47) with gap `0 < δ_num < 1`,
  `‖(I − e^{−iθ}A)⁻¹‖ ≤ 2(1 + √2)‖Π_in‖/δ_num`;
* (54) if `A_in`, `A_out` are diagonalizable with per-block eigenbasis condition number at most
  `κ_V` and `0 < δ_eig ≤ min_{λ ∈ Spec(A)} ||λ| − 1|` (48), then
  `‖(I − e^{−iθ}A)⁻¹‖ ≤ 2κ_V‖Π_in‖/δ_eig`. -/
theorem proposition_7 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A)
    (hP : rieszCircle A ≠ 0) :
    (∀ c δ : ℝ, 1 ≤ c → 0 < δ → δ < 1 → HasSpectralSetsGap A (rieszCircle A) c δ →
      ∀ θ : ℝ, specNorm ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) ≤ 2 * c * specNorm (rieszCircle A) / δ) ∧
    (∀ δn : ℝ, 0 < δn → δn < 1 → NumRangeGap A (rieszCircle A) δn →
      ∀ θ : ℝ, specNorm ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) ≤ 2 * (1 + Real.sqrt 2) * specNorm (rieszCircle A) / δn) ∧
    (∀ κ δe : ℝ, 0 < δe → BlocksDiag A (rieszCircle A) κ → EigGapLB A δe →
      ∀ θ : ℝ, specNorm ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) ≤ 2 * κ * specNorm (rieszCircle A) / δe) := by sorry

end QObliqueEig
