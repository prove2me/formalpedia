-- Prove2me | Theorems.hex_be.hex_b0.Thm_KeylQIT_Coding_theorem_6_2_2
-- name    : KeylQIT.Coding.theorem_6_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:33:03.582482+00:00
-- url     : https://prove2.me/theorems/beb05522-f8bd-5c2c-b093-da5396714130
-- title:
--   Theorem 6.2.2 (Holevo) — C_{c,1}(T) = sup over ensembles of S(∑ p_j T*ρ_j) − ∑ p_j S(T*ρ_j) (corrected: C_{c,1} with separable encodings and unrestricted decodings)
-- statement:
--   For a quantum channel $T:\mathcal B(\mathcal H)\to\mathcal B(\mathcal H)$ on a finite dimensional Hilbert space, the one-shot classical capacity is
--   $$C_{c,1}(T)=\sup_{p_j,\rho_j}\Big[S\Big(\sum_jp_jT^*[\rho_j]\Big)-\sum_jp_jS\big(T^*[\rho_j]\big)\Big],$$
--   where the supremum is over all finite probability distributions $(p_j)$ and collections of density operators $(\rho_j)$ of the same (arbitrary finite) length, and $S$ is the von Neumann entropy in bits. Here $C_{c,1}(T)$ is the capacity of Definition 6.1.1 for $\mathcal C_2$ in which the encodings $E:\mathcal B(\mathcal H)^{\otimes M}\to\mathcal C_2^{\otimes N}$ must prepare separable states (convex combinations of product states with respect to the $M$ channel uses) and the decodings $D:\mathcal C_2^{\otimes N}\to\mathcal B(\mathcal H)^{\otimes M}$ are arbitrary channels.
--
--   Notation (Keyl, Sections 6.1–6.2): $\mathcal H=\mathbb C^\iota$ for a finite nonempty index type; a channel $T:\mathcal A_1\to\mathcal A_2$ is a unital completely positive map in the Heisenberg picture and $T^*$ its Schrödinger dual, $\operatorname{tr}(T^*(\rho)A)=\operatorname{tr}(\rho\,T(A))$; $\|T\|_{cb}=\sup_n\|T\otimes\mathrm{Id}_n\|$ (6.1); $c\ge0$ is an achievable rate for an error quantity $\Delta(M,N)$ if $\Delta(M_j,N_j)\to0$ for all sequences with $M_j\to\infty$ and $\limsup_j N_j/M_j<c$ (Definition 6.1.1), and the capacity is the supremum of achievable rates in $[0,\infty]$; $C_c(T)=C(T,\mathcal C_2)$ uses $\Delta(T^{\otimes M},\mathcal C_2^{\otimes N})=\inf_{E,D}\|ET^{\otimes M}D-\mathrm{Id}\|_{cb}$ over all channels $E:\mathcal A_2^{\otimes M}\to\mathcal C_2^{\otimes N}$, $D:\mathcal C_2^{\otimes N}\to\mathcal A_1^{\otimes M}$ (6.2), (6.11), with $\mathcal C_d$ the diagonal matrices; entropies are in bits with $0\log0=0$.
--
--   Differences from the source:
--   - correction: C_{c,1}(T) = sup_{E,D} C_c(ETD) over encodings E : B(H) → C₂ and decodings D : C₂ → B(H) (6.23), "alternatively" Definition 6.1.1 with encodings preparing separable states and decodings leading to separable observables (p. 82) → C_{c,1}(T) = capacityOf (sepErrorDelta T): Definition 6.1.1 for 𝔅 = C₂ with the encodings E : B(H)^{⊗M} → C₂^{⊗N} restricted to those preparing separable states of H^{⊗M} and all channels D : C₂^{⊗N} → B(H)^{⊗M} as decodings; reason: as printed the result is false: ETD is a channel C₂ → C₂, so by Theorem 6.2.1 C_c(ETD) ≤ log₂ 2 = 1 and (6.23) gives C_{c,1}(Id_{B(ℂ³)}) ≤ 1, while the ensemble of three orthogonal pure states gives (6.25) ≥ log₂ 3 (and (6.24) would give C_c(Id_{B(ℂ³)}) ≤ 1 against (6.5)); Holevo [80] proves (6.25) for product-state encodings with collective decodings, and with product decodings the value can be strictly smaller (Sasaki et al. 1998); see DISPROOF.md
--   - encoding: separable states (Subsection 2.2.3: closed convex hull of product states) → IsSeparableState M σ: σ ∈ convexHull ℝ of the product density matrices piKron ρ; reason: in finite dimension the convex hull of the compact set of product states is closed; same instances
--   - encoding: supremum over all probability distributions p_j and collections of density operators ρ_j → ⨆ n : ℕ, p : Fin n → ℝ in stdSimplex ℝ (Fin n), ρ : Fin n → Matrix ι ι ℂ with IsDensity (ρ j), of ENNReal.ofReal (holevoQuantity T p ρ); reason: finite ensembles of every size; the Holevo quantity is ≥ 0 by concavity of S, so ofReal loses nothing; same value
--   - encoding: finite dimensional Hilbert space H (standing assumption, p. 12), B(H) → H = ℂ^ι for a finite nonempty index type ι, B(H) = Matrix ι ι ℂ (the observable algebra ⊤); reason: every finite dimensional Hilbert space is ℂ^d; ι nonempty excludes only the zero space, which has no states (2.1); same instances
--   - encoding: quantum channel T : B(H) → B(H) (unital completely positive, Heisenberg picture, Definition 2.3.1, p. 20) and its Schrödinger dual T* → linear map T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ with IsChannel ⊤ ⊤ T; T* = schrodingerDual T, T*(ρ)_{ij} = tr(ρ T(|j⟩⟨i|)); reason: the defining relation tr(T*(ρ)A) = tr(ρ T(A)) determines T*; same instances
--   - encoding: capacities in [0, ∞] (C(T, B) = ∞ allowed, p. 79), limsup N_j/M_j of real ratios → values in ℝ≥0∞; the ratio N_j/M_j is computed in ℝ≥0∞; reason: M_j → ∞, so only finitely many M_j = 0 and the limsup is unchanged; same instances
--   - encoding: entropies S(·) with log₂ (the capacity unit is bits, cf. (6.21)) → S(p) = (∑ Real.negMulLog p_x)/ln 2 and S(ρ) = Re tr(cfc Real.negMulLog ρ)/ln 2; reason: −t log₂ t = negMulLog t / ln 2 with 0 log 0 = 0, applied to the eigenvalues of the self-adjoint ρ; same values
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 6.2.2, p. 82

import Definitions.hex_9d.hex_b9.Def_KeylQIT_Coding_Capacities

open scoped ENNReal NNReal

namespace KeylQIT.Coding

/-- Keyl, arXiv:quant-ph/0202122v1, Theorem 6.2.2 (Holevo), p. 82 (corrected: separable encodings
with unrestricted decodings in the definition of `C_{c,1}`): the one-shot classical capacity of a
quantum channel `T : B(ℂ^ι) → B(ℂ^ι)` (Heisenberg picture) is
`C_{c,1}(T) = sup_{p_j, ρ_j} [S(∑_j p_j T*[ρ_j]) − ∑_j p_j S(T*[ρ_j])]` (6.25), the supremum over
all finite probability distributions `p_j` and collections of density operators `ρ_j`, with the
von Neumann entropy in bits. -/
theorem theorem_6_2_2 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hT : KeylQIT.Capacity.IsChannel ⊤ ⊤ T) :
    oneShotClassicalCapacity T =
      ⨆ (n : ℕ) (p : Fin n → ℝ) (ρ : Fin n → Matrix ι ι ℂ) (_ : p ∈ stdSimplex ℝ (Fin n))
        (_ : ∀ j, IsDensity (ρ j)), ENNReal.ofReal (holevoQuantity T p ρ) := by sorry

end KeylQIT.Coding
