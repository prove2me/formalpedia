-- Prove2me | Theorems.hex_5a.hex_8c.Thm_EntPurification_theorem_1
-- name    : EntPurification.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:16.897514+00:00
-- url     : https://prove2.me/theorems/5a8cc819-0225-5785-8778-d1b1a5a57b02
-- title:
--   Theorem 1 (Continuity of the Entanglement of Purification)
-- statement:
--   There is $\varepsilon_0>0$ such that for all finite $d_A,d_B$ and all density matrices $\rho,\sigma$ on $H_{d_A}\otimes H_{d_B}$ with Bures distance $D(\rho,\sigma)\le\varepsilon_0$ ($D=2\sqrt{1-F}$, $F$ the square-root fidelity),
--   $$|E_p(\rho)-E_p(\sigma)|\le20D(\rho,\sigma)\log d_{AB}-D(\rho,\sigma)\log D(\rho,\sigma),\qquad d_{AB}=d_Ad_B.$$
--
--   Differences from the source:
--   - reading: "Let ρ and σ be two density matrices on H_dA ⊗ H_dB with Bures distance D(ρ, σ) ≤ ε ... for small enough ε" → ∃ ε₀ > 0, ∀ finite A B, ∀ ρ σ, D(ρ, σ) ≤ ε₀ → (12); reason: one threshold for all dimensions: the proof of Theorem 2 applies Theorem 1 to ρ^{⊗k} as k → ∞, and the proof's Fannes-type estimate has a dimension-free threshold
--   - encoding: D log D at D = 0 → Real.logb 2 0 = 0, so the term is 0; reason: the usual convention 0 log 0 = 0
--   - encoding: Ep(ρ) = min over purifications ψ ∈ H_{AA′} ⊗ H_{BB′} of E(ψ) (Eq. (4)) → Ep ρ = sInf over all a, b : ℕ and unit vectors ψ on (A × Fin a) × (B × Fin b) with Tr_{A′B′}|ψ⟩⟨ψ| = ρ of S(Tr_{AA′}|ψ⟩⟨ψ|); reason: every finite purifying system is Fin a up to relabelling, which does not change the entropy; attainment of the minimum is the separate Lemma 1; the set is nonempty for a density matrix and bounded below by 0
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Theorem 1, p. 4

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Theorem 1, p. 4.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Theorem 1 (Continuity of the Entanglement of Purification)** (p. 4). There is `ε₀ > 0`
such that for all finite `A, B` and all density matrices `ρ, σ` on `A ⊗ B` with Bures distance
`D(ρ, σ) ≤ ε₀` (`D = 2√(1 − F)`):
`|Ep(ρ) − Ep(σ)| ≤ 20 D(ρ, σ) log d_{AB} − D(ρ, σ) log D(ρ, σ)`. -/
theorem theorem_1 : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (ρ σ : Matrix (A × B) (A × B) ℂ), IsDensityOperator ρ → IsDensityOperator σ →
      bures ρ σ ≤ ε₀ →
      |Ep ρ - Ep σ| ≤
        20 * bures ρ σ * Real.logb 2 ((Fintype.card A * Fintype.card B : ℕ) : ℝ) -
          bures ρ σ * Real.logb 2 (bures ρ σ) := by sorry

end EntPurification
