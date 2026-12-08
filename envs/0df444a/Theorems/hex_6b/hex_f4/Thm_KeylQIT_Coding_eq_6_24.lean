-- Prove2me | Theorems.hex_6b.hex_f4.Thm_KeylQIT_Coding_eq_6_24
-- name    : KeylQIT.Coding.eq_6_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:33:10.1082+00:00
-- url     : https://prove2.me/theorems/6bf4a6c3-29f4-50cf-897c-82894ee61cb5
-- title:
--   Equation (6.24) — C_{c,1}(T) ≤ C_c(T) = sup_{M ∈ ℕ} C_{c,1}(T^{⊗M})/M (corrected: C_{c,1} with separable encodings and unrestricted decodings)
-- statement:
--   For a quantum channel $T:\mathcal B(\mathcal H)\to\mathcal B(\mathcal H)$ on a finite dimensional Hilbert space,
--   $$C_{c,1}(T)\le C_c(T)=\sup_{M\in\mathbb N}\frac1M\,C_{c,1}(T^{\otimes M}),$$
--   where $C_{c,1}$ is the one-shot classical capacity: Definition 6.1.1 for $\mathcal C_2$ with encodings $E:\mathcal B(\mathcal H)^{\otimes M}\to\mathcal C_2^{\otimes N}$ that prepare separable states (with respect to the $M$ factors) and arbitrary decodings $D:\mathcal C_2^{\otimes N}\to\mathcal B(\mathcal H)^{\otimes M}$; $C_{c,1}(T^{\otimes M})$ treats $T^{\otimes M}$ as one channel on $\mathcal B(\mathcal H^{\otimes M})$. Both the inequality and the regularization identity are asserted.
--
--   Notation (Keyl, Sections 6.1–6.2): $\mathcal H=\mathbb C^\iota$ for a finite nonempty index type; a channel $T:\mathcal A_1\to\mathcal A_2$ is a unital completely positive map in the Heisenberg picture and $T^*$ its Schrödinger dual, $\operatorname{tr}(T^*(\rho)A)=\operatorname{tr}(\rho\,T(A))$; $\|T\|_{cb}=\sup_n\|T\otimes\mathrm{Id}_n\|$ (6.1); $c\ge0$ is an achievable rate for an error quantity $\Delta(M,N)$ if $\Delta(M_j,N_j)\to0$ for all sequences with $M_j\to\infty$ and $\limsup_j N_j/M_j<c$ (Definition 6.1.1), and the capacity is the supremum of achievable rates in $[0,\infty]$; $C_c(T)=C(T,\mathcal C_2)$ uses $\Delta(T^{\otimes M},\mathcal C_2^{\otimes N})=\inf_{E,D}\|ET^{\otimes M}D-\mathrm{Id}\|_{cb}$ over all channels $E:\mathcal A_2^{\otimes M}\to\mathcal C_2^{\otimes N}$, $D:\mathcal C_2^{\otimes N}\to\mathcal A_1^{\otimes M}$ (6.2), (6.11), with $\mathcal C_d$ the diagonal matrices; entropies are in bits with $0\log0=0$.
--
--   Differences from the source:
--   - correction: C_{c,1}(T) = sup_{E,D} C_c(ETD) over encodings E : B(H) → C₂ and decodings D : C₂ → B(H) (6.23), "alternatively" Definition 6.1.1 with encodings preparing separable states and decodings leading to separable observables (p. 82) → C_{c,1}(T) = capacityOf (sepErrorDelta T): Definition 6.1.1 for 𝔅 = C₂ with the encodings E : B(H)^{⊗M} → C₂^{⊗N} restricted to those preparing separable states of H^{⊗M} and all channels D : C₂^{⊗N} → B(H)^{⊗M} as decodings; reason: as printed the result is false: ETD is a channel C₂ → C₂, so by Theorem 6.2.1 C_c(ETD) ≤ log₂ 2 = 1 and (6.23) gives C_{c,1}(Id_{B(ℂ³)}) ≤ 1, while the ensemble of three orthogonal pure states gives (6.25) ≥ log₂ 3 (and (6.24) would give C_c(Id_{B(ℂ³)}) ≤ 1 against (6.5)); Holevo [80] proves (6.25) for product-state encodings with collective decodings, and with product decodings the value can be strictly smaller (Sasaki et al. 1998); see DISPROOF.md
--   - encoding: sup over M ∈ ℕ of (1/M) C_{c,1}(T^{⊗M}) → ⨆ M, ⨆ (_ : 0 < M), oneShotClassicalCapacity (tensorPow M T) / M in ℝ≥0∞; reason: 1/M requires M ≥ 1; x/M = (1/M)x in ℝ≥0∞; same value
--   - encoding: T^{⊗M} : B(H)^{⊗M} → B(H)^{⊗M} → tensorPow M T on Matrix (Fin M → ι) (Fin M → ι) ℂ, H^{⊗M} = ℂ^{Fin M → ι}; reason: T^{⊗M}(A₁ ⊗ ⋯ ⊗ A_M) = T(A₁) ⊗ ⋯ ⊗ T(A_M); same instances
--   - encoding: finite dimensional Hilbert space H (standing assumption, p. 12), B(H) → H = ℂ^ι for a finite nonempty index type ι, B(H) = Matrix ι ι ℂ (the observable algebra ⊤); reason: every finite dimensional Hilbert space is ℂ^d; ι nonempty excludes only the zero space, which has no states (2.1); same instances
--   - encoding: quantum channel T : B(H) → B(H) (unital completely positive, Heisenberg picture, Definition 2.3.1, p. 20) and its Schrödinger dual T* → linear map T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ with IsChannel ⊤ ⊤ T; T* = schrodingerDual T, T*(ρ)_{ij} = tr(ρ T(|j⟩⟨i|)); reason: the defining relation tr(T*(ρ)A) = tr(ρ T(A)) determines T*; same instances
--   - encoding: capacities in [0, ∞] (C(T, B) = ∞ allowed, p. 79), limsup N_j/M_j of real ratios → values in ℝ≥0∞; the ratio N_j/M_j is computed in ℝ≥0∞; reason: M_j → ∞, so only finitely many M_j = 0 and the limsup is unchanged; same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (6.24) (one-shot versus full classical capacity), p. 82

import Definitions.hex_9d.hex_b9.Def_KeylQIT_Coding_Capacities

open scoped ENNReal NNReal

namespace KeylQIT.Coding

/-- Keyl, arXiv:quant-ph/0202122v1, Equation (6.24) (one-shot versus full classical capacity),
p. 82: for a quantum channel `T : B(ℂ^ι) → B(ℂ^ι)` (Heisenberg picture),
`C_{c,1}(T) ≤ C_c(T) = sup_{M ∈ ℕ} (1/M) C_{c,1}(T^{⊗M})`, where `C_{c,1}` is the one-shot
classical capacity (separable encodings, arbitrary decodings) and `C_c(T) = C(T, C₂)`; the
supremum runs over `M ≥ 1` and `T^{⊗M}` is a channel on `B((ℂ^ι)^{⊗M})`. -/
theorem eq_6_24 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hT : KeylQIT.Capacity.IsChannel ⊤ ⊤ T) :
    oneShotClassicalCapacity T ≤ KeylQIT.Capacity.classicalCapacity ⊤ ⊤ T ∧
      KeylQIT.Capacity.classicalCapacity ⊤ ⊤ T =
        ⨆ (M : ℕ) (_ : 0 < M), oneShotClassicalCapacity (KeylQIT.Capacity.tensorPow M T) / (M : ℝ≥0∞) := by sorry

end KeylQIT.Coding
