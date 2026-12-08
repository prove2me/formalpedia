-- Prove2me | Theorems.hex_bf.hex_2e.Thm_KeylQIT_EntMeasures_theorem_5_1_3
-- name    : KeylQIT.EntMeasures.theorem_5_1_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:28.952563+00:00
-- url     : https://prove2.me/theorems/bf2e6fb8-79c5-5b4d-be91-cebf95ce1164
-- title:
--   Theorem 5.1.3 (corrected: Axiom E4 added) — $E_D(\rho)\le E(\rho)\le E_C(\rho)$ for every measure satisfying E0, E1, E2, E4, E5b
-- statement:
--   Let $E$ be an entanglement measure, i.e. a family of real functions, one on the state space $\mathcal S(\mathcal H\otimes\mathcal K)$ of every finite dimensional bipartite system, satisfying
--
--   * **E0**: $E(\rho)\ge0$ for every state $\rho$;
--   * **E1**: $E$ vanishes on separable states, and $E(\sigma)\le E(|\Omega\rangle\langle\Omega|)=\log_2 d$ for all states $\sigma$ of $\mathbb C^d\otimes\mathbb C^d$ and every maximally entangled $\Omega$;
--   * **E2**: $E(T(\rho))\le E(\rho)$ for every state $\rho$ and every LOCC channel $T$;
--   * **E4**: for Hilbert spaces $\mathcal H_N$ and states $\rho_N,\sigma_N\in\mathcal S(\mathcal H_N\otimes\mathcal H_N)$ with $\|\rho_N-\sigma_N\|_1\to0$, $\dfrac{E(\rho_N)-E(\sigma_N)}{1+\log_2\dim\mathcal H_N}\to0$;
--   * **E5b**: $N^{-1}E(\rho^{\otimes N})=E(\rho)$ for every state $\rho$ and $N\ge1$ (tensor factors reshuffled so that Alice's come first).
--
--   Then for every finite dimensional $\mathcal H,\mathcal K$ and every state $\rho\in\mathcal S(\mathcal H\otimes\mathcal K)$,
--   $$E_D(\rho)\le E(\rho)\le E_C(\rho),$$
--   where $E_D(\rho)=\sup_{(T_N)}\limsup_N \log_2(d_N)/N$ over all distillation protocols (LOCC channels $T_N^*$ from $\mathcal H^{\otimes N}\otimes\mathcal K^{\otimes N}$ to $\mathbb C^{d_N}\otimes\mathbb C^{d_N}$ with $\|T_N^*(\rho^{\otimes N})-|\Omega_N\rangle\langle\Omega_N|\|_1\to0$ for maximally entangled $\Omega_N$), and $E_C(\rho)=\inf_{(T_N)}\liminf_N\log_2(d_N)/N$ over all dilution protocols ($\|\rho^{\otimes N}-T_N^*(|\Omega_N\rangle\langle\Omega_N|)\|_1\to0$). $E_D$ and $E_C$ take values in the extended reals.
--
--   The book states the theorem with E0, E1, E2 and E5b only; the continuity axiom E4 is added (see the first difference).
--
--   Differences from the source:
--   - correction: hypotheses E0, E1, E2 and E5b → hypotheses E0, E1, E2, E4 and E5b (AxiomE4 is the continuity axiom (5.1) as printed); reason: the theorem is false as printed: the zero-error distillable entanglement E_0(ρ) = lim_N N^{-1} log₂ max{d : some LOCC T maps ρ^{⊗N} exactly to a maximally entangled state of ℂ^d ⊗ ℂ^d} satisfies E0, E1, E2 and E5b, but for ψ = √p|00⟩ + √(1−p)|11⟩ with 1/2 < p < 1 Nielsen's theorem gives E_0(ψ) = −log₂ p < H(p) = E_D(ψ) (DISPROOF.md). The upper bound fails as printed as well: the regularized exact (zero-error) entanglement cost satisfies E0, E1, E2 and E5b and equals 1 > H(p) = E_C(ψ) on the same ψ (Schmidt rank 2^N of ψ^{⊗N}). The book itself says on p. 63 that E4 'is a crucial assumption in Theorem 5.1.2 and 5.1.3', the cited source [89] assumes continuity, and right after the theorem (p. 66) the book remarks that no measure of the subsection satisfies all its assumptions although E_D and E_C are said to satisfy E0, E1, E2 and E5b, which fits only if E4 is among them; excluded: measures that are not asymptotically continuous
--   - encoding: finite dimensional Hilbert spaces H, K; an entanglement measure is a family of functions, one on each S(H ⊗ K), compatible with restriction to subspaces → H = ℂ^a, K = ℂ^b for finite types a, b; E is the published DHRUniq.BipartiteFunctional (one real function on the matrices over a × b for every a, b), read only at density matrices; reason: every finite dimensional Hilbert space is ℂ^a for a finite type; E2 (local isometries and their left inverses are LOCC) makes E invariant under local unitaries and compatible with restriction, so neither the identification nor the compatibility clause changes an instance
--   - encoding: LOCC channel T in the Heisenberg picture (Subsection 3.2.6: chains of local instruments and parameter dependent operations, (3.55)), acting on states as T* → the published WildeQIT.EntManip.IsLOCC on maps of density matrices (Schrödinger picture): finite compositions of one-way rounds Σ_x F^x ⊗ G^x (an instrument on one side, a channel conditioned on its outcome on the other), intermediate dimensions arbitrary; reason: the chain (3.55) continued in both directions is a composition of such rounds, the earlier outcomes being kept in local classical registers; dropping particles is a partial trace, a channel with smaller output; T* is the Schrödinger dual of the unital T
--   - reading: 'If we allow Alice and Bob to drop some of their particles, i.e. the operations they perform need not be unital, we get a LOCC channel' (p. 36) → the LOCC channel is trace preserving (unital in the Heisenberg picture); only the branches of the instruments are trace non-increasing; reason: a channel is unital by Definition 2.3.1; Axiom E2 evaluates E at T(ρ), which must be a state, and (5.8), (5.11) compare T*(·) with normalized states
--   - encoding: ρ^{⊗N} with the tensor factors reshuffled, 'all Alice particles to the left' (p. 62) → the published DHRUniq.tensorPowMat ρ N on (Fin N → a) × (Fin N → b), entries ∏_i ρ((x_i, y_i), (x'_i, y'_i)); reason: exactly the reshuffled tensor power
--   - encoding: N^{-1} E(ρ^{⊗N}) = E(ρ) (E5b) → (N : ℝ)⁻¹ * E(ρ^{⊗N}) = E(ρ) for N ≥ 1; reason: N^{-1} is undefined at N = 0
--   - encoding: separable state ρ = Σ_j λ_j ρ_j^{(1)} ⊗ ρ_j^{(2)}, λ_j > 0 (Definition 2.2.5) → IsSeparable: a density matrix equal to a finite sum Σ_{j<r} w_j • (ρA_j ⊗ₖ ρB_j) with w_j > 0 and density matrices ρA_j, ρB_j; reason: in finite dimension every convex decomposition can be taken finite (Carathéodory)
--   - encoding: maximally entangled Ω = d^{-1/2} Σ_j φ_j ⊗ ψ_j with orthonormal bases φ, ψ of H, d = dim H ((3.2)) → IsMaxEntVec Ω: Ω(x, y) = d^{-1/2} Σ_j U x j · V y j for unitary U, V, and Ω a unit vector; reason: the columns of a unitary are an orthonormal basis; the unit-vector clause only excludes the zero-dimensional space, where there is no state
--   - encoding: E_D(ρ) = sup over protocols of lim sup log₂(d_N)/N (5.9); E_C(ρ) = inf over protocols of lim inf log₂(d_N)/N (5.12) → ED, EC in EReal: ⨆ (resp. ⨅) over d : ℕ → ℕ admitting a distillation (resp. dilution) protocol of Filter.limsup (resp. liminf) of (log₂ d_N / N : EReal); E(ρ) compared through the coercion ℝ → EReal; reason: the sup and inf and the lim sup and lim inf are always defined in EReal, so no junk value enters; the protocol also fixes T_0, Ω_0 at N = 0, which always exist (d_0 = 1) and do not affect lim sup or lim inf
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 5.1.3, p. 66

import Mathlib
import Definitions.hex_0b.hex_a9.Def_DHRUniq_BipartiteFunctional
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_c5.hex_0c.Def_KeylQIT_EntMeasures_Axioms
import Definitions.hex_bd.hex_04.Def_KeylQIT_EntMeasures_EDEC

namespace KeylQIT.EntMeasures

/-- **Theorem 5.1.3** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 5.1.3, p. 66; corrected: Axiom E4 added). For each
entanglement measure `E` satisfying E0, E1, E2, E4 and E5b and each state `ρ ∈ S(H ⊗ K)` we have
`E_D(ρ) ≤ E(ρ) ≤ E_C(ρ)`.

`E` is a family of functions on the states of all finite dimensional bipartite systems
(published `DHRUniq.BipartiteFunctional`); `H = ℂ^a`, `K = ℂ^b`; `E_D` (5.9) and `E_C` (5.12)
are `EReal`-valued. The continuity Axiom E4 (5.1) is a hypothesis: the book calls it "a crucial
assumption in Theorem 5.1.2 and 5.1.3" (p. 63), and without it the lower bound fails (the
zero-error distillation rate satisfies E0, E1, E2, E5b and is strictly below `E_D` on a
non-maximally entangled pure two-qubit state). -/
theorem theorem_5_1_3 (E : DHRUniq.BipartiteFunctional)
    (hE0 : AxiomE0 E) (hE1 : AxiomE1 E) (hE2 : AxiomE2 E) (hE4 : AxiomE4 E) (hE5b : AxiomE5b E)
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    ED ρ ≤ ((E ρ : ℝ) : EReal) ∧ ((E ρ : ℝ) : EReal) ≤ EC ρ := by sorry

end KeylQIT.EntMeasures
