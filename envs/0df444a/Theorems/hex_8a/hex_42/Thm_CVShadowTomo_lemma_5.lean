-- Prove2me | Theorems.hex_8a.hex_42.Thm_CVShadowTomo_lemma_5
-- name    : CVShadowTomo.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:24.264907+00:00
-- url     : https://prove2.me/theorems/8a42c342-f374-544d-b6ef-98acb076563d
-- title:
--   Lemma 5 — $\mathcal M(Z)=\int d\mu(S)\,\mathcal G_{I,2(TS)^{-1}(TS)^{-\intercal}}(Z)$ and $\chi_{\mathcal M(Z)}=\chi_Z\,f_{\mu,T}$
-- statement:
--   Let $\mu$ be a probability measure on $\mathrm{Sp}(2m)$ and $T\in\mathrm{Sp}(2m)$. For every trace-class $Z$ on $\mathcal H_m$, the measurement channel (52),
--   $\mathcal M(Z)=\int d\mu(S)\int\frac{d^{2m}x}{(2\pi)^m}\langle\psi_x|U_SZU_S^\dagger|\psi_x\rangle U_S^\dagger\psi_xU_S$, satisfies
--   $$\mathcal M(Z)=\int d\mu(S)\,\mathcal G_{I,\,2(TS)^{-1}(TS)^{-\intercal}}(Z)\quad(53),$$
--   with $\mathcal G_{X,Y}$ the Gaussian channel (46), and its characteristic function is
--   $$\chi_{\mathcal M(Z)}(x)=\int d\mu(S)\,\chi_Z(x)e^{-\frac12\|TSx\|^2}=\chi_Z(x)f_{\mu,T}(x)\quad(54).$$
--
--   Differences from the source:
--   - encoding: operators on ℋ_m = L²(ℝ^m), trace class 𝒯₁, trace norm ‖·‖₁, states 𝒟(ℋ_m) → Fock-basis coefficient arrays on ℓ²(ℕ^m) (`Op`), the published nuclear trace class, `traceSize` (valued in [0, ∞], = ∞ off the trace class) and `State` (Dependency50.P33); reason: the Fock basis {|n⟩} is an orthonormal basis of L²(ℝ^m) (p. 6); the same operators, norms and states
--   - encoding: D(x) = e^{−ix^⊺ΩR} (20), characteristic function χ_Z(x) = Tr[Z D(x)] (28), block ordering R = (X_1..X_m, P_1..P_m) → Fock coefficients ⟨n|D(x)|n′⟩ = Π_j displacementMatrix(α_j(x))(n_j, n′_j) with α_j(x) = (x_j + i x_{j+m})/√2 (published Dependency50.P39 single-mode ⟨k|exp(z a† − z̄ a)|l⟩); χ_Z(x) = Σ_n Σ_k ⟨n|Z|k⟩⟨k|D(x)|n⟩; reason: this is (22) of the paper; phase-space points are functions on `ι ⊕ ι` with `inl j` = x_j, `inr j` = x_{j+m}; no other convention is involved
--   - encoding: operators given by their characteristic function: U_S Z U_S^† (35), 𝒢_{X,Y}(Z) (46), U_T^†|0⟩⟨0|U_T → `ofChar χ`, the Weyl inversion (29) ⟨n|Z|n′⟩ = ∫ d^{2m}x/(2π)^m χ(x)⟨n|D(−x)|n′⟩; U_S Z U_S^† = ofChar(x ↦ χ_Z(S^{−1}x)); reason: (29) inverts (28) on trace-class operators, and U_S^† D(x) U_S = D(S^{−1}x) by (35); only conjugation by U_S enters, so the metaplectic phase of U_S is irrelevant
--   - encoding: identities between operators given by integrals (weakly convergent) → equality of every Fock matrix element, the integrals of matrix elements as Bochner integrals; reason: an operator is determined by its matrix elements; the paper's operator integrals converge in the weak sense (p. 6, (24); p. 7, (29))
--   - reading: μ a probability distribution on Sp(2m) (p. 8) → `IsSympProb μ`: a probability measure on real 2m × 2m matrices carried by the symplectic matrices (μ-a.e. S S Ω S^⊺ = Ω); reason: Sp(2m) is a closed subset of the matrices; a probability measure on it is the same as one on matrices concentrated on it
--   - reading: ℳ “defined in (1)” → ℳ of (52) (`measChan`); reason: (52) is the paper’s explicit form of the channel (1) of the introduction (p. 8)
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Lemma 5, p. 9

import Mathlib
import Definitions.hex_2d.hex_91.Def_CVShadowTomo_Protocol

open MeasureTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass)

/-- Lemma 5 (arXiv:2211.07578v2, p. 9). Let `μ` be a probability measure on `Sp(2m)` and
`T ∈ Sp(2m)`. For every trace-class `Z`, the measurement channel (52) satisfies
`ℳ(Z) = ∫dμ(S) 𝒢_{I, 2(TS)^{−1}(TS)^{−⊺}}(Z)` (53) (entrywise in the Fock basis), and its
characteristic function is `χ_{ℳ(Z)}(x) = χ_Z(x) f_{μ,T}(x)` (54). -/
theorem lemma_5 {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure (PMat ι))
    (hμ : IsSympProb μ) (T : PMat ι) (hT : IsSymplectic T) (Z : Op ι) (hZ : IsTraceClass Z) :
    (∀ n n' : Occ ι, measChan μ T Z n n' =
        ∫ S, gaussChan 1 ((2 : ℝ) • ((T * S)⁻¹ * ((T * S)⁻¹).transpose)) Z n n' ∂μ) ∧
      ∀ x : Phase ι, charFn (measChan μ T Z) x = charFn Z x * (fMu μ T x : ℂ) := by sorry

end CVShadowTomo
