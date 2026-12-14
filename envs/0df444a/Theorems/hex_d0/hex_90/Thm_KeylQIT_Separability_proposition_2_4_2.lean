-- Prove2me | Theorems.hex_d0.hex_90.Thm_KeylQIT_Separability_proposition_2_4_2
-- name    : KeylQIT.Separability.proposition_2_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:17:34.341773+00:00
-- url     : https://prove2.me/theorems/d090f380-2cec-5f85-99b2-a93a0ed2f0c2
-- title:
--   Proposition 2.4.2 — every entangled state has an entanglement witness
-- statement:
--   Let $H$, $K$ be finite dimensional and $\rho$ an entangled state on $H\otimes K$, i.e. a density matrix that is not separable. Then there is an operator $A$ on $H\otimes K$ (an entanglement witness for $\rho$) with $\rho(A)=\mathrm{tr}(\rho A)<0$ and $\sigma(A)=\mathrm{tr}(\sigma A)\ge0$ for every separable state $\sigma$ on $H\otimes K$. Both inequalities are in the order of $\mathbb C$: the two expectation values are real, the first negative, the second nonnegative. No normalization of $A$ is asserted.
--
--   Differences from the source:
--   - encoding: states and functionals in B*(H ⊗ K) on finite dimensional Hilbert spaces H, K → complex matrices indexed by finite types H × K; a state is QAlgorithms.IsDensityMatrix (PSD, trace 1); reason: finite dimension; B*(H ⊗ K) is identified with operators through ρ(A) = tr(ρA), as on p. 22; same instances
--   - encoding: separable: ρ = Σ_j λ_j ρ_j^(1) ⊗ ρ_j^(2), finitely many terms, states ρ_j^(k), weights λ_j > 0 (Definition 2.2.5) → QAlgorithms.Entanglement.IsSeparableDensity: weights w_j ≥ 0 with Σ_j w_j = 1, density matrices A_j, B_j; reason: zero-weight terms can be dropped and Σ λ_j = tr ρ = 1 for a state, so both define the same set of states
--   - encoding: Hilbert spaces H, K → instance arguments [Nonempty H] [Nonempty K] (required by IsSeparableDensity); reason: a state exists only on a nonzero space; the hypothesis that ρ is a density matrix already excludes empty index types
--   - encoding: ρ(A) < 0 and σ(A) ≥ 0 for an operator A → tr(ρA) < 0 and 0 ≤ tr(σA) in the partial order of ℂ (real and negative, real and nonnegative); reason: the source's inequalities presuppose real values; ComplexOrder states exactly that
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Proposition 2.4.2, p. 22

import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability

open scoped Matrix ComplexOrder

namespace KeylQIT.Separability

/-- **Proposition 2.4.2** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Proposition 2.4.2, p. 22). For every entangled state `ρ` on `H ⊗ K`
(a density matrix that is not separable) there is an operator `A` on `H ⊗ K`, an *entanglement
witness* for `ρ`, with `ρ(A) = tr(ρA) < 0` and `σ(A) = tr(σA) ≥ 0` for every separable state `σ`
(`IsSeparableDensity σ` already makes `σ` a density matrix).

The inequalities are in the order of `ℂ` (`ComplexOrder`): `z < 0` means `z` is real and negative,
`0 ≤ z` means `z` is real and nonnegative, so both expectation values are asserted to be real. -/
theorem proposition_2_4_2 {H K : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (ρ : Matrix (H × K) (H × K) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hent : ¬ QAlgorithms.Entanglement.IsSeparableDensity ρ) :
    ∃ A : Matrix (H × K) (H × K) ℂ, (ρ * A).trace < 0 ∧
      ∀ σ : Matrix (H × K) (H × K) ℂ,
        QAlgorithms.Entanglement.IsSeparableDensity σ → 0 ≤ (σ * A).trace := by sorry

end KeylQIT.Separability
