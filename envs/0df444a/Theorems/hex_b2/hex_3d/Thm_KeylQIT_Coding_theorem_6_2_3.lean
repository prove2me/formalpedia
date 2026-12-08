-- Prove2me | Theorems.hex_b2.hex_3d.Thm_KeylQIT_Coding_theorem_6_2_3
-- name    : KeylQIT.Coding.theorem_6_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:33:04.221717+00:00
-- url     : https://prove2.me/theorems/b23d49da-430e-5b7e-9e87-a0b92f3a2bac
-- title:
--   Theorem 6.2.3 (Bennett–Shor–Smolin–Thapliyal) — the entanglement assisted capacity is C_e(T) = sup_ρ I(ρ, T)
-- statement:
--   For a quantum channel $T:\mathcal B(\mathcal H)\to\mathcal B(\mathcal H)$ on a finite dimensional Hilbert space, the entanglement assisted classical capacity is
--   $$C_e(T)=\sup_\rho I(\rho,T),\qquad I(\rho,T)=S(\rho)+S(T^*\rho)-S(\rho,T),$$
--   the supremum over all input states $\rho$, where $S(\rho,T)=S[(T^*\otimes\mathrm{Id})(|\Psi\rangle\langle\Psi|)]$ is the entropy exchange for a purification $\Psi\in\mathcal H\otimes\mathcal H$ of $\rho$ and $S$ is the von Neumann entropy in bits. $C_e(T)$ is defined as $C_c(T)$ (Definition 6.1.1, (6.2)) with the encodings and decodings replaced by dense coding protocols: Alice and Bob share a maximally entangled state of $\mathbb C^d\otimes\mathbb C^d$ ($d\ge1$ arbitrary); for the message $z\in\{0,1\}^N$ Alice applies a channel $E_z:\mathcal B(\mathcal H)^{\otimes M}\to\mathcal B(\mathbb C^d)$ to her half and sends the result through $T^{\otimes M}$; Bob applies an observable $D:\mathcal C_2^{\otimes N}\to\mathcal B(\mathcal H^{\otimes M}\otimes\mathbb C^d)$ to the channel output and his half; the error is $\|F-\mathrm{Id}\|_{cb}$ for the resulting classical channel $F$ on $\mathcal C_2^{\otimes N}$.
--
--   Notation (Keyl, Sections 6.1–6.2): $\mathcal H=\mathbb C^\iota$ for a finite nonempty index type; a channel $T:\mathcal A_1\to\mathcal A_2$ is a unital completely positive map in the Heisenberg picture and $T^*$ its Schrödinger dual, $\operatorname{tr}(T^*(\rho)A)=\operatorname{tr}(\rho\,T(A))$; $\|T\|_{cb}=\sup_n\|T\otimes\mathrm{Id}_n\|$ (6.1); $c\ge0$ is an achievable rate for an error quantity $\Delta(M,N)$ if $\Delta(M_j,N_j)\to0$ for all sequences with $M_j\to\infty$ and $\limsup_j N_j/M_j<c$ (Definition 6.1.1), and the capacity is the supremum of achievable rates in $[0,\infty]$; $C_c(T)=C(T,\mathcal C_2)$ uses $\Delta(T^{\otimes M},\mathcal C_2^{\otimes N})=\inf_{E,D}\|ET^{\otimes M}D-\mathrm{Id}\|_{cb}$ over all channels $E:\mathcal A_2^{\otimes M}\to\mathcal C_2^{\otimes N}$, $D:\mathcal C_2^{\otimes N}\to\mathcal A_1^{\otimes M}$ (6.2), (6.11), with $\mathcal C_d$ the diagonal matrices; entropies are in bits with $0\log0=0$.
--
--   Differences from the source:
--   - reading: "dense coding protocols" in place of the encodings and decodings of Definition 6.1.1 and (6.2); sender and receiver share "an (arbitrary) amount of (maximally) entangled states" (p. 83); dense coding (4.12): Alice applies an operation D_x to her half of a shared state σ, Bob measures E_y on both particles → eaErrorDelta: infimum over d ≥ 1, the maximally entangled state of ℂ^d ⊗ ℂ^d, channels E z : B(H)^{⊗M} → B(ℂ^d) (Alice, one per message z ∈ C₂^{⊗N}) and a channel D : C₂^{⊗N} → B(H^{⊗M} ⊗ ℂ^d) (Bob), of ‖F − Id‖_cb for the classical channel F(f)(z) = ⟨Ω, (E z T^{⊗M} ⊗ Id)(D f) Ω⟩; reason: in (4.12) Alice's operation maps her particle to the transmitted one; here the transmitted system is the input of T^{⊗M}, so her operations are channels from her half ℂ^d to H^{⊗M}; the amount of entanglement (d) is arbitrary and the shared state maximally entangled, as the page says
--   - encoding: S(ρ, T) = S[(T ⊗ Id)(|Ψ⟩⟨Ψ|)] for a purification Ψ ∈ H ⊗ H with tr₁|Ψ⟩⟨Ψ| = tr₂|Ψ⟩⟨Ψ| = ρ (6.26) → the purification Ψ = ∑_{ij} (√ρ)_{ij} e_i ⊗ e_j, whose reduced state on the first factor (where T* acts) is ρ and on the second ρ̄; entropyExchange ρ T = S((T* ⊗ Id)(|Ψ⟩⟨Ψ|)); reason: two purifications with the same reduced state on the first factor differ by a partial isometry on the second factor, which leaves the entropy of (T* ⊗ Id)(|Ψ⟩⟨Ψ|) unchanged; same value
--   - encoding: sup_ρ I(ρ, T) over input states ρ ∈ B*(H) → ⨆ ρ with IsDensity ρ, ENNReal.ofReal (quantumMutualInfo ρ T); reason: I(ρ, T) ≥ 0 (it is a mutual information of the state (T* ⊗ Id)(|Ψ⟩⟨Ψ|)), so ofReal loses nothing; same value
--   - encoding: finite dimensional Hilbert space H (standing assumption, p. 12), B(H) → H = ℂ^ι for a finite nonempty index type ι, B(H) = Matrix ι ι ℂ (the observable algebra ⊤); reason: every finite dimensional Hilbert space is ℂ^d; ι nonempty excludes only the zero space, which has no states (2.1); same instances
--   - encoding: quantum channel T : B(H) → B(H) (unital completely positive, Heisenberg picture, Definition 2.3.1, p. 20) and its Schrödinger dual T* → linear map T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ with IsChannel ⊤ ⊤ T; T* = schrodingerDual T, T*(ρ)_{ij} = tr(ρ T(|j⟩⟨i|)); reason: the defining relation tr(T*(ρ)A) = tr(ρ T(A)) determines T*; same instances
--   - encoding: capacities in [0, ∞] (C(T, B) = ∞ allowed, p. 79), limsup N_j/M_j of real ratios → values in ℝ≥0∞; the ratio N_j/M_j is computed in ℝ≥0∞; reason: M_j → ∞, so only finitely many M_j = 0 and the limsup is unchanged; same instances
--   - encoding: entropies S(·) with log₂ (the capacity unit is bits, cf. (6.21)) → S(p) = (∑ Real.negMulLog p_x)/ln 2 and S(ρ) = Re tr(cfc Real.negMulLog ρ)/ln 2; reason: −t log₂ t = negMulLog t / ln 2 with 0 log 0 = 0, applied to the eigenvalues of the self-adjoint ρ; same values
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 6.2.3, p. 83

import Definitions.hex_9d.hex_b9.Def_KeylQIT_Coding_Capacities

open scoped ENNReal NNReal

namespace KeylQIT.Coding

/-- Keyl, arXiv:quant-ph/0202122v1, Theorem 6.2.3 (Bennett–Shor–Smolin–Thapliyal), p. 83: the
entanglement assisted capacity `C_e(T)` of a quantum channel `T : B(ℂ^ι) → B(ℂ^ι)` (Heisenberg
picture; Definition 6.1.1 with dense coding protocols) is `C_e(T) = sup_ρ I(ρ, T)` (6.28), the
supremum over all input states `ρ` of the quantum mutual information (6.27) in bits. -/
theorem theorem_6_2_3 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hT : KeylQIT.Capacity.IsChannel ⊤ ⊤ T) :
    eaClassicalCapacity T =
      ⨆ (ρ : Matrix ι ι ℂ) (_ : IsDensity ρ), ENNReal.ofReal (quantumMutualInfo ρ T) := by sorry

end KeylQIT.Coding
