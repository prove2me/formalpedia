-- Prove2me | Theorems.hex_77.hex_a0.Thm_OneShotDecoupling_lemma_B_3
-- name    : OneShotDecoupling.lemma_B_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:00.983635+00:00
-- url     : https://prove2.me/theorems/77a0e556-aacf-5fee-9aad-11163aeb143e
-- title:
--   Lemma B.3 — extension with equal purified distance (corrected: rank σ_A ≤ rank ρ_A)
-- statement:
--   Let $\rho_{AB}\in\mathcal S_\le(\mathcal H_{AB})$ and $\sigma_A\in\mathcal S_\le(\mathcal H_A)$ with $\operatorname{rank}\sigma_A\le\operatorname{rank}\rho_A$. Then there exists $T_A\in\mathcal L(\mathcal H_A)$ such that $\sigma_{AB}=(T_A\otimes\mathbb 1_B)\rho_{AB}(T_A^\dagger\otimes\mathbb 1_B)\in\mathcal S_\le(\mathcal H_{AB})$ is an extension of $\sigma_A$ ($\operatorname{Tr}_B\sigma_{AB}=\sigma_A$) and $P(\rho_{AB},\sigma_{AB})=P(\rho_A,\sigma_A)$.
--
--   The rank hypothesis is a correction: the printed lemma (p. 36) has no rank condition and is false without it.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - correction: for every ρ_AB ∈ S_≤ and σ_A ∈ S_≤ an extension σ_AB = (T_A ⊗ 𝟙)ρ_AB(T_A ⊗ 𝟙)† of σ_A with P(ρ_AB, σ_AB) = P(ρ_A, σ_A) exists → the same under the added hypothesis rank σ_A ≤ rank ρ_A; reason: counterexample to the printed claim: H_A = H_B = C², ρ_AB = |00⟩⟨00|, σ_A = 𝟙/2; every T_A gives Tr_B σ_AB = T_A|0⟩⟨0|T_A†, of rank ≤ 1, so no extension of the stated form exists. The hypothesis is necessary (conjugation by T_A ⊗ 𝟙 cannot raise the rank of the A-marginal), and it is what makes step (161) σ_A^{1/2}V_AV_A†σ_A^{1/2} = σ_A valid with a unitary polar factor V_A mapping supp ρ_A onto a space containing supp σ_A. Excluded cases: exactly the pairs with rank σ_A > rank ρ_A, for which the conclusion is false
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma B.3, p. 36

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma B.3** (corrected), p. 36, (160). Let `ρ_AB ∈ S_≤(H_AB)` and `σ_A ∈ S_≤(H_A)` with
`rank σ_A ≤ rank ρ_A` (the added hypothesis). Then there is `T_A ∈ L(H_A)` such that
`σ_AB = (T_A ⊗ 𝟙_B) ρ_AB (T_A† ⊗ 𝟙_B) ∈ S_≤(H_AB)` is an extension of `σ_A` (`Tr_B σ_AB = σ_A`) with
`P(ρ_AB, σ_AB) = P(ρ_A, σ_A)`. -/
theorem lemma_B_3 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : LeftoverQKD.IsSubnorm ρ)
    (σA : Matrix A A ℂ) (hσ : LeftoverQKD.IsSubnorm σA)
    (hrank : σA.rank ≤ (QFairEx.ptraceRight ρ).rank) :
    ∃ T : Matrix A A ℂ,
      LeftoverQKD.IsSubnorm ((T ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (T ⊗ₖ (1 : Matrix B B ℂ))ᴴ) ∧
      QFairEx.ptraceRight ((T ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (T ⊗ₖ (1 : Matrix B B ℂ))ᴴ) = σA ∧
      LeftoverQKD.purifiedDist ρ ((T ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (T ⊗ₖ (1 : Matrix B B ℂ))ᴴ) =
        LeftoverQKD.purifiedDist (QFairEx.ptraceRight ρ) σA := by sorry

end OneShotDecoupling
