-- Prove2me | Theorems.hex_a1.hex_44.Thm_TwoQubitBinegativity_theorem_1
-- name    : TwoQubitBinegativity.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:19.231461+00:00
-- url     : https://prove2.me/theorems/a1443581-e0ca-5cf2-89c0-1b201bda49d5
-- title:
--   Theorem 1 — the positive part of $\sigma^{T_B}$ is PPT, and its partial transpose is positive definite when $\sigma$ is entangled
-- statement:
--   Let $\sigma$ be a two-qubit state (a trace-one positive semidefinite operator on $\mathbb C^2\otimes\mathbb C^2$), $T_B$ the partial transpose on the second qubit, and $P=(\sigma^{T_B})_+$ the positive part of the Hermitian operator $\sigma^{T_B}$.
--
--   (i) $P$ is a PPT operator: $P\ge0$ and $P^{T_B}\ge0$.
--
--   (ii) If $\sigma$ is entangled (not a finite convex combination of products of qubit states), then $P^{T_B}$ is full rank, i.e. positive definite: $P^{T_B}>0$.
--
--   Differences from the source:
--   - reading: P^{T_B} is full rank → P^{T_B} is positive definite; reason: the paper states the goal as 'P^{T_B} > 0 (positive definite)' (p. 2) and proves P^{T_B} > 0 (p. 3); with clause (i) (P^{T_B} ≥ 0) full rank and positive definite coincide
--   - encoding: the positive part P is a PPT state → P ≥ 0 and P^{T_B} ≥ 0, P unnormalized; reason: the paper calls P the (unnormalized) positive part (p. 2) and does not track normalization; PPT means both operators are positive semidefinite
-- source:
--   S. Ishizaka, Binegativity and geometry of entangled states in two qubits, arXiv:quant-ph/0308056v3, Theorem 1, p. 3

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.hex_46.hex_5b.Def_QAlgorithms_Papers_Independent_Dependency50_P32
import Definitions.hex_86.hex_03.Def_TwoQubitBinegativity_PositivePart

open QAlgorithms (IsDensityMatrix)
open QAlgorithms.Entanglement (IsSeparableDensity)
open QAlgorithms.Papers.Independent.Dependency50.P32 (partialTranspose)

open scoped Matrix ComplexOrder

namespace TwoQubitBinegativity

/-- **Theorem 1** (arXiv:quant-ph/0308056v3, p. 3). Let `σ` be a two-qubit state (a positive
semidefinite trace-one matrix on `ℂ² ⊗ ℂ²`, indexed by `Fin 2 × Fin 2`, Alice first) and let
`P = (σ^{T_B})₊` be the spectral positive part of its partial transpose on the second qubit.
(i) `P` is a PPT operator: `P ≥ 0` and `P^{T_B} ≥ 0`.
(ii) If `σ` is entangled (not a finite convex combination of products `ρ_A ⊗ ρ_B` of qubit
density matrices), then `P^{T_B}` is full rank, i.e. positive definite. -/
theorem theorem_1 :
    (∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (posPart (partialTranspose σ)).PosSemidef ∧
        (partialTranspose (posPart (partialTranspose σ))).PosSemidef) ∧
    (∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      ¬ IsSeparableDensity σ →
        (partialTranspose (posPart (partialTranspose σ))).PosDef) := by sorry

end TwoQubitBinegativity
