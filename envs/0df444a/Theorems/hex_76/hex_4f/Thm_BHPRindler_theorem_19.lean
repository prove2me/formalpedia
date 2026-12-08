-- Prove2me | Theorems.hex_76.hex_4f.Thm_BHPRindler_theorem_19
-- name    : BHPRindler.theorem_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:31.974455+00:00
-- url     : https://prove2.me/theorems/764f74e5-d901-5d37-8437-c8f6d2b9be49
-- title:
--   Theorem 19 — the qudit Unruh channel is conjugate degradable: $\mathcal E_c(\psi_A)=z\bar\sigma_A+(1-z)\omega_0$
-- statement:
--   For every $d\ge2$ and $0\le z<1$, the qudit Unruh channel $\mathcal E$ (Definition 11) is conjugate degradable (Definition 18): there is a quantum channel $\check D$ from $\bigoplus_{k\ge1}\mathrm{Sym}^k$ to $\bigoplus_{k\ge0}\mathrm{Sym}^k$ with $\check D\circ\mathcal E=C\circ\mathcal E_c$ on input states. Explicitly, for every input state $\rho$ on $\mathbb C^d$,
--   $$\mathcal E_c(\rho)=z\,\bar\sigma_A+(1-z)\,\omega_0,\qquad\sigma_A=\mathcal E(\rho),$$
--   where $\bar\sigma_A$ is the entrywise conjugate placed with A-block $k$ in C-block $k+1$ (the same $k$-photon tuples), and $\omega_0=(1-z)^d(|0\ldots0\rangle\langle0\ldots0|\oplus zI\oplus z^2I\oplus\cdots)$ is a diagonal state independent of $\sigma_A$ (its diagonal sums to $1$).
--
--   Differences from the source:
--   - generalization: E_c(ψ_A) = z σ̄_A + (1 − z) ω₀ for pure input qudits ψ_A → the same identity for every density matrix ρ on ℂ^d; reason: specializes to pure ρ = ψψ†; the channel is extended linearly and tr ρ = 1
--   - reading: Ď ∘ E = C ∘ E_c as maps → Ď(E(ρ)) = conj(E_c(ρ)) for every density matrix ρ; reason: C ∘ E_c is antilinear on all operators while Ď ∘ E is linear; C is the transpose on Hermitian operators, so the identity is meant on states
--   - encoding: ω₀ a diagonal state → omega0 explicitly diagonal with entries (1−z)^d z^{|I|} ≥ 0, and HasSum of the diagonal = 1; reason: the formula is the paper’s (p. 30); trace one is stated
--   - encoding: σ̄_A added to an operator on the environment → embedAC (A-block k ↦ C-block k+1, vacuum row and column zero); reason: the block shift of (81)–(83)
--   - encoding: Definition 11: E(ψ) = Tr_C U ψ U† with U = ⊗ᵢ U_{AᵢCᵢ}(r) on the full Fock space → E(ρ) = Tr_C(VρV†) with V the isometry (50)/(74) from the d-rail input ℂ^d into ℓ²(⊕_{k≥1}Sym^k ⊗ ⊕_{k≥0}Sym^k), extended linearly to mixed inputs; reason: the channel is only applied to the d-rail input (44), where (47)–(50) give exactly this action; z = tanh² r, (1−z)^{(d+1)/2} = 1/cosh^{d+1} r
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Theorem 19, p. 28

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Theorem 19** (arXiv:1007.0997v3, p. 28). For `d ≥ 2` and `0 ≤ z < 1`, the qudit Unruh channel
`E` is conjugate degradable (Definition 18): some channel `Ď` satisfies `Ď ∘ E = C ∘ E_c`. The
explicit transformation to the complementary output is (73): for every input state `ρ` on `ℂ^d`,
`E_c(ρ) = z σ̄_A + (1 − z) ω₀` with `σ_A = E(ρ)` (A-block `k` placed in C-block `k+1`, the same
`k`-photon tuples) and `ω₀ = (1−z)^d (|0…0⟩⟨0…0| ⊕ zI ⊕ z²I ⊕ …)` a diagonal state independent of
`σ_A` (its diagonal sums to one). -/
theorem theorem_19 (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    IsConjDegradable (unruh d z) (unruhComp d z) ∧
    (∀ ρ : Matrix (Fin d) (Fin d) ℂ, DepolGaussian.IsDensity ρ →
      unruhComp d z ρ =
        (z : ℂ) • embedAC ((unruh d z ρ).map star) + ((1 - z : ℝ) : ℂ) • omega0 d z) ∧
    HasSum (fun I : Occ d => (1 - z) ^ d * z ^ photons I) 1 := by sorry

end BHPRindler
