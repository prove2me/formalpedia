-- Prove2me | Theorems.hex_63.hex_36.Thm_IndistCorr_eq_36_boson_wootters
-- name    : IndistCorr.eq_36_boson_wootters
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:58.240006+00:00
-- url     : https://prove2.me/theorems/63362606-04c1-5eba-8f9d-6a8408fb6c80
-- title:
--   Eq. (36): Wootters' formula for two bosons in $\mathbb C^2$, $C(\rho)=\max\{0,\lambda_1-\lambda_2-\lambda_3\}$ (corrected: eigenvalues, not singular values)
-- statement:
--   For every mixed state $\rho$ of two bosons sharing a two-dimensional single-particle space (a density matrix on the three-dimensional space $S(\mathbb C^2\otimes\mathbb C^2)$), the convex-roof correlation measure (33) built on the bosonic concurrence (30) equals
--   $$C_B(\rho)=\max\{0,\lambda_1-\lambda_2-\lambda_3\},\qquad(36)$$
--   where $\lambda_1\ge\lambda_2\ge\lambda_3$ are the square roots of the eigenvalues of $\rho\tilde\rho$, $\tilde\rho=D\rho D^{-1}$, $D=RK$.
--
--   Differences from the source:
--   - correction: λᵢ = square roots of the "singular values" of ρρ̃ → square roots of the eigenvalues (characteristic-polynomial roots) of ρρ̃; reason: the page says these values "can readily be shown to be always real and non-negative" and takes the formula over from Wootters' (34), whose λᵢ are eigenvalue square roots; singular values of the non-normal ρρ̃ differ in general (planning check, source_audit evidence on p. 16)
--   - encoding: S(ℂ²⊗ℂ²), its states and D = RK → 3×3 matrices in the ordered basis of (29); D = bosDualMat·K computed from (27)-(28); reason: coordinates in the paper's own basis of (29)
--   - encoding: real non-negative eigenvalues of ρρ̃ → Real.sqrt of the real part of each root; reason: the eigenvalues are real and non-negative (p. 16), so taking the real part changes nothing
--   - encoding: inf over decompositions ρ = Σ pᵢ|φᵢ⟩⟨φᵢ| (33) → sInf over finite decompositions with pᵢ > 0, Σpᵢ = 1, normalized φᵢ; reason: the same set; nonempty (spectral decomposition) and bounded below by 0
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Eq. (36), p. 16 (PDF 16)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_d3.hex_de.Def_IndistCorr_TwoBody

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Eq. (36)** (arXiv:quant-ph/0203060v1, p. 16). For every mixed state `ρ` of two bosons with a
two-dimensional single-particle space (a density matrix on the three-dimensional space
`S(ℂ²⊗ℂ²)`, in the coordinates `bosBasis` of (29)), the convex roof (33) of the bosonic
concurrence (30) equals `max{0, λ₁ − λ₂ − λ₃}`, where `λ₁ ≥ λ₂ ≥ λ₃` are the square roots of the
eigenvalues of `ρρ̃`, `ρ̃ = DρD⁻¹`, `D = RK`. -/
theorem eq_36_boson_wootters (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : IsDensity ρ) :
    convexRoof bosConcurrence ρ =
      woottersValue (woottersLambdas (ρ * dualConj bosDualMat ρ)) := by sorry

end IndistCorr
