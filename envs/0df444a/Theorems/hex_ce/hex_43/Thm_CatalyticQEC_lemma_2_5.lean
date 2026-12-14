-- Prove2me | Theorems.hex_ce.hex_43.Thm_CatalyticQEC_lemma_2_5
-- name    : CatalyticQEC.lemma_2_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:23.016483+00:00
-- url     : https://prove2.me/theorems/ce436efc-0b67-5f3e-84df-bb3e609c539f
-- title:
--   Lemma 2.5 — U^{−1}(C₀) is a simultaneous eigenspace of {U^{−1}AU : A ∈ G′₀}
-- statement:
--   Let $U$ be a unitary on a finite-dimensional space, $G_0'$ a set of operators and $C_0$ a subspace. (a) If every $A\in G_0'$ acts on $C_0$ as a scalar $\alpha_A$, then every $U^{-1}AU$ acts on $U^{-1}(C_0)$ as the same scalar. (b) If $C_0=\{\psi: A\psi=\alpha_A\psi\ \forall A\in G_0'\}$, then $U^{-1}(C_0)=\{\psi:U^{-1}AU\psi=\alpha_A\psi\ \forall A\in G_0'\}$.
--
--   Differences from the source:
--   - generalization: Pauli operators from G′_0 on n qubits → arbitrary operators on ℂ^ι, ι any finite type; reason: the proof uses only Aψ = αψ; Pauli operators are a special case
--   - reading: "is a simultaneous eigenspace" → (a) every operator acts as a scalar on the subspace; (b) the subspace equals the joint eigenspace for the given eigenvalues; reason: both senses are used: (a) is the proof's, (b) is how Theorem 2.4 clause 2 uses the lemma
--   - encoding: U^{−1} → star U; reason: U is unitary
-- source:
--   arXiv:quant-ph/0608027v2, Lemma 2.5, p. 16

import Mathlib
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Lemma 2.5 (p. 16).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Lemma 2.5** (p. 16), for arbitrary operators on a finite-dimensional space. (a) If every `A ∈ G'_0`
acts as a scalar on `C_0`, then every `U^{-1} A U` acts as the same scalar on `U^{-1}(C_0)`; (b) if `C_0` is
exactly the joint eigenspace `{ψ : A ψ = α_A ψ ∀ A ∈ G'_0}`, then `U^{-1}(C_0)` is exactly the joint
eigenspace `{ψ : U^{-1} A U ψ = α_A ψ ∀ A ∈ G'_0}`. -/
theorem lemma_2_5 {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (G' : Set (Matrix ι ι ℂ)) (C₀ : Submodule ℂ (ι → ℂ)) :
    ((∀ A ∈ G', ∃ a : ℂ, ∀ ψ ∈ C₀, A *ᵥ ψ = a • ψ) →
      ∀ A ∈ G', ∃ a : ℂ, ∀ ψ ∈ C₀.map (Matrix.toLin' (star U)), (star U * A * U) *ᵥ ψ = a • ψ) ∧
    (∀ a : Matrix ι ι ℂ → ℂ, (C₀ : Set (ι → ℂ)) = {ψ | ∀ A ∈ G', A *ᵥ ψ = a A • ψ} →
      ((C₀.map (Matrix.toLin' (star U)) : Submodule ℂ (ι → ℂ)) : Set (ι → ℂ)) =
        {ψ | ∀ A ∈ G', (star U * A * U) *ᵥ ψ = a A • ψ}) := by sorry

end CatalyticQEC
