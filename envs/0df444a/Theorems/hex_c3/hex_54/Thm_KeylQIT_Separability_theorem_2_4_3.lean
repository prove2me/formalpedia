-- Prove2me | Theorems.hex_c3.hex_54.Thm_KeylQIT_Separability_theorem_2_4_3
-- name    : KeylQIT.Separability.theorem_2_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:19:07.413331+00:00
-- url     : https://prove2.me/theorems/c3545862-b6c4-5e83-8100-1bec83777b9b
-- title:
--   Theorem 2.4.3 — in $2\times2$ and $2\times3$ dimensions a state is separable iff its partial transpose is positive
-- statement:
--   Let $\dim H=2$ and $\dim K\in\{2,3\}$. A state $\rho$ on $H\otimes K$ is separable if and only if its partial transpose $(\mathrm{Id}\otimes\Theta)\rho$ (transposition on $K$) is positive semidefinite. Both directions are stated.
--
--   Differences from the source:
--   - encoding: states and functionals in B*(H ⊗ K) on finite dimensional Hilbert spaces H, K → complex matrices indexed by finite types H × K; a state is QAlgorithms.IsDensityMatrix (PSD, trace 1); reason: finite dimension; B*(H ⊗ K) is identified with operators through ρ(A) = tr(ρA), as on p. 22; same instances
--   - encoding: separable: ρ = Σ_j λ_j ρ_j^(1) ⊗ ρ_j^(2), finitely many terms, states ρ_j^(k), weights λ_j > 0 (Definition 2.2.5) → QAlgorithms.Entanglement.IsSeparableDensity: weights w_j ≥ 0 with Σ_j w_j = 1, density matrices A_j, B_j; reason: zero-weight terms can be dropped and Σ λ_j = tr ρ = 1 for a state, so both define the same set of states
--   - encoding: Hilbert spaces H, K → instance arguments [Nonempty H] [Nonempty K] (required by IsSeparableDensity); reason: a state exists only on a nonzero space; the hypothesis that ρ is a density matrix already excludes empty index types
--   - encoding: dim H = 2, dim K = 2, 3 → Fintype.card H = 2 and (Fintype.card K = 2 ∨ Fintype.card K = 3); reason: dimension of the index type; same instances
--   - encoding: transposition Θ in an arbitrary but fixed orthonormal basis of K → transposition in the canonical basis of the index type K; reason: positivity of (Id ⊗ Θ)ρ does not depend on the chosen basis (changing the basis conjugates the partial transpose by a unitary 1 ⊗ U)
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 2.4.3, p. 23

import Definitions.hex_1e.hex_4c.Def_KeylQIT_Separability_Basic
import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability

open scoped Matrix ComplexOrder

namespace KeylQIT.Separability

/-- **Theorem 2.4.3** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 2.4.3, p. 23). Let `dim H = 2` and `dim K ∈ {2, 3}`. A state `ρ`
on `H ⊗ K` is separable iff its partial transpose `(Id ⊗ Θ)ρ` (transposition on `K`) is
positive semidefinite. -/
theorem theorem_2_4_3 {H K : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (hH : Fintype.card H = 2) (hK : Fintype.card K = 2 ∨ Fintype.card K = 3)
    (ρ : Matrix (H × K) (H × K) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    QAlgorithms.Entanglement.IsSeparableDensity ρ ↔ IsPPT ρ := by sorry

end KeylQIT.Separability
