-- Prove2me | Theorems.hex_be.hex_fc.Thm_QCapNoEncoding_lemma_3
-- name    : QCapNoEncoding.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:34.023209+00:00
-- url     : https://prove2.me/theorems/befc399c-a236-52a6-8859-cf659e0cd599
-- title:
--   Lemma 3 — a purification $\Psi$ of $\mathrm{Tr}_B\rho$ with $\dim H_C=\dim H_A+1$ and $\langle\Psi|\rho\otimes|0_C\rangle\langle0_C||\Psi\rangle=\lambda_{\max}^2$
-- statement:
--   Let $\rho$ be a density operator on $H_A\otimes H_B$ (finite-dimensional). Then there is a purification $|\Psi\rangle$ of $\operatorname{Tr}_B\rho$ into $H_A\otimes H_B\otimes H_C$ with $\dim H_C=\dim H_A+1$, that is, a unit vector with $\operatorname{Tr}_{BC}|\Psi\rangle\langle\Psi|=\operatorname{Tr}_B\rho$, such that
--   $$\langle\Psi|(\rho\otimes|0_C\rangle\langle0_C|)|\Psi\rangle=\lambda_{\max}^2\qquad(34),$$
--   where $\lambda_{\max}$ is the largest eigenvalue of $\rho$ and $|0_C\rangle$ is a fixed unit vector of $H_C$.
--
--   Differences from the source:
--   - encoding: H_C a Hilbert space with dim H_C = dim H_A + 1 and a unit vector |0_C⟩ → H_C = C^(Option α), |0_C⟩ the basis vector at none; reason: any two such pairs (space, unit vector) are related by a unitary on H_C, which preserves both conclusions; Fintype.card (Option α) = card α + 1
--   - encoding: ρ ⊗ |0_C⟩⟨0_C| on (H_A ⊗ H_B) ⊗ H_C → its reindexing by the associator to H_A ⊗ (H_B ⊗ H_C), where Ψ lives; reason: Lean convention; the same operator
--   - reading: 'a purification |Ψ⟩ of Tr_B ρ into H_A ⊗ H_B ⊗ H_C' → a unit vector Ψ with Tr_{BC} |Ψ⟩⟨Ψ| = Tr_B ρ; reason: the purified system is H_A (Tr_B ρ is an operator on H_A) and the purifying system is H_B ⊗ H_C, as in (36)
--   - encoding: finite-dimensional Hilbert spaces → finite index types α, β, vectors as functions to C and operators as matrices; reason: Lean convention; an empty type makes the hypotheses unsatisfiable (no unit vector or density operator exists), so no instance is added or lost
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Lemma 3, p. 10

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic

open Matrix
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-- Lemma 3 (p. 10): for a density operator `ρ` on `H_A ⊗ H_B = ℂ^(α × β)` there is a purification
`Ψ` of `Tr_B ρ` in `H_A ⊗ H_B ⊗ H_C` with `H_C = ℂ^(Option α)` (so `dim H_C = dim H_A + 1`, and
`|0_C⟩` is the basis vector `none`): `Ψ` is a unit vector, `Tr_{BC} |Ψ⟩⟨Ψ| = Tr_B ρ`, and
`⟨Ψ|(ρ ⊗ |0_C⟩⟨0_C|)|Ψ⟩ = λ_max²`, `λ_max` the largest eigenvalue of `ρ`. The operator
`ρ ⊗ |0_C⟩⟨0_C|` on `(H_A ⊗ H_B) ⊗ H_C` is moved to `H_A ⊗ (H_B ⊗ H_C)` by reassociation. -/
theorem lemma_3 {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (hρ : IsDensity ρ) :
    ∃ Ψ : α × (β × Option α) → ℂ, IsUnitVec Ψ ∧ ptraceRight (proj Ψ) = ptraceRight ρ ∧
      expect Ψ (Matrix.reindex (Equiv.prodAssoc α β (Option α)) (Equiv.prodAssoc α β (Option α))
        (tensorState ρ (Matrix.single (none : Option α) none 1))) =
        lambdaMax hρ.1.isHermitian ^ 2 := by sorry

end QCapNoEncoding
