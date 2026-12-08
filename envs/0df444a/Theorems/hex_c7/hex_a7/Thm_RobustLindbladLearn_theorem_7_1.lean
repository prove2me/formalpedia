-- Prove2me | Theorems.hex_c7.hex_a7.Thm_RobustLindbladLearn_theorem_7_1
-- name    : RobustLindbladLearn.theorem_7_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:25.401687+00:00
-- url     : https://prove2.me/theorems/c7a7c7da-e223-5d17-bf47-21c0ab58878d
-- title:
--   Theorem 7.1 — single-coefficient lower bound c/(t_max²ε₁²) for adaptive product-Pauli protocols
-- statement:
--   Theorem 7.1 (Single-coefficient lower bound), arXiv:2606.23652v2, p. 41. There is a universal c > 0 such that for every n, every nonidentity Pauli string R with |supp R| ≤ k, every t_max > 0 and ε₁ > 0, and every adaptive protocol with product-Pauli shots (Section 7: arbitrary tensor-product inputs, evolution times in [0, t_max], single-qubit Pauli measurements of every qubit, adaptive choices and a randomized estimator) outputting χ̂_{R,I}: if, for both θ ∈ {−2ε₁, +2ε₁} and L_θ(ρ) = −i[θR, ρ], Pr_θ[|χ̂_{R,I} − χ_{R,I}(L_θ)| ≤ ε₁] ≥ 2/3, then the protocol uses at least c/(t_max² ε₁²) samples.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: adaptive protocol with product-Pauli shots (Section 7) → AdProtocol: an initial seed with arbitrary finite law; per shot an arbitrary product of single-qubit states, a time in [0, t_max] and a Pauli basis for each qubit, all functions of the seed and the past transcript; a randomized estimator of the transcript; reason: the access model of p. 40; finite randomness covers randomized choices
--   - encoding: χ_{R,I} → chi (L_θ) R 0 (equal to −iθ); reason: definition (8)
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Theorem 7.1, p. 41

import Mathlib
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Theorem 7.1 (Single-coefficient lower bound), arXiv:2606.23652v2, p. 41. There is a universal
`c > 0` such that for every `n`, every nonidentity Pauli string `R` with `|supp R| ≤ k`, every
`t_max > 0` and `ε₁ > 0`, and every adaptive protocol with product-Pauli shots (Section 7: arbitrary
tensor-product inputs, evolution times in `[0, t_max]`, single-qubit Pauli measurements of every
qubit, adaptive choices and a randomized estimator) outputting `χ̂_{R,I}`: if, for both
`θ ∈ {−2ε₁, +2ε₁}` and `L_θ(ρ) = −i[θR, ρ]`, `Pr_θ[|χ̂_{R,I} − χ_{R,I}(L_θ)| ≤ ε₁] ≥ 2/3`, then the
protocol uses at least `c/(t_max² ε₁²)` samples. -/
theorem theorem_7_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ) (R : Pauli n), R ≠ 0 → weight R ≤ k →
      ∀ (tmax ε₁ : ℝ), 0 < tmax → 0 < ε₁ → ∀ P : AdProtocol n ℂ, P.Admissible tmax →
        (∀ θ : ℝ, (θ = -2 * ε₁ ∨ θ = 2 * ε₁) →
          2 / 3 ≤ adProb P (hamSuper (((θ : ℝ) : ℂ) • pm R))
            (fun z => ‖z - chi (hamSuper (((θ : ℝ) : ℂ) • pm R)) R 0‖ ≤ ε₁)) →
        c / (tmax ^ 2 * ε₁ ^ 2) ≤ (P.N : ℝ) := by sorry

end RobustLindbladLearn
