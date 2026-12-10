-- Prove2me | Theorems.hex_67.hex_60.Thm_EisertEntQIT_SchmidtMeasure_lemma_2_21
-- name    : EisertEntQIT.SchmidtMeasure.lemma_2_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:08:34.303753+00:00
-- url     : https://prove2.me/theorems/6760a70d-c66d-5f57-be8d-0a0b27a29a12
-- title:
--   Lemma 2.21 — $E_S$ is subadditive, $E_S(\sigma\otimes\rho)\le E_S(\sigma)+E_S(\rho)$
-- statement:
--   Let $\sigma$ and $\rho$ be states of $N$-partite quantum systems held by the same parties $A_1,\dots,A_N$ (party $A_k$ holds the $k$-th factor of both). Then $E_S(\sigma\otimes\rho)\le E_S(\sigma)+E_S(\rho)$.
--
--   Differences from the source:
--   - generalization: σ, ρ states on the same H → states on possibly different N-partite systems (local bases ι k and ι′ k); reason: taking ι′ = ι gives the book's statement
--   - encoding: states of quantum systems held by the same parties → the grouped tensor product: party k holds the k-th factor of every system (local basis ι k × ι′ k, resp. Fin n → ι k); reason: this is the book's meaning of "held by the same parties" (p. 47); the result is again an N-partite system
--   - reading: E_S(σ) = min Σ_i λ_i E_S(|ψ_i⟩⟨ψ_i|) over decompositions (2.132) (Eq. (2.131)) → E_S(σ) = sInf of the same value set over finite pure-state decompositions; reason: the book writes min; the definition takes the infimum without asserting attainment, which equals the minimum whenever it exists
--   - generalization: the N-partite system of §2.3 with N ≥ 2 parties (multi-partite; k-splits with k = 2, …, N, pp. 43-44) → every N ∈ ℕ, including N = 0 and N = 1; reason: the N ≥ 2 instances are the book's statement; for N ≤ 1 every vector is a product vector, so every Schmidt measure involved is 0
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 2.21, p. 47

import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic
import Definitions.hex_bb.hex_bc.Def_EisertEntQIT_SchmidtMeasure_TensorProducts

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.SchmidtMeasure

/-- **Lemma 2.21** (p. 47). `E_S` is subadditive: `E_S(σ ⊗ ρ) ≤ E_S(σ) + E_S(ρ)` for all states
`σ`, `ρ` of `N`-partite quantum systems held by the same parties (party `A_k` holds the `k`-th
factor of both). -/
theorem lemma_2_21 {N : ℕ} {ι ι' : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (σ : Op ι) (ρ : Op ι') (hσ : IsDensity σ) (hρ : IsDensity ρ) :
    schmidtMeasure (groupedKron σ ρ) ≤ schmidtMeasure σ + schmidtMeasure ρ := by sorry

end EisertEntQIT.SchmidtMeasure
