-- Prove2me | Theorems.hex_8a.hex_a1.Thm_DeFinettiAnyDist_lemma_8
-- name    : DeFinettiAnyDist.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:22.569129+00:00
-- url     : https://prove2.me/theorems/8aa1cab3-593f-5fed-8b94-cffa0e0a5e29
-- title:
--   Lemma 8 — bounds on $a_{nk}$ and on $\|L_j\|_\infty$
-- statement:
--   **Lemma 8.** Let $d_A,d_B\ge1$, $E\simeq AB$, integrals over $\mathcal P_{ABE}(\tau_A)$ as in (98), and $F_{\hat\phi}=|\langle\hat\phi|\hat\psi\rangle|^2$ for the fixed $\hat\psi\in\mathcal P_{ABE}(\tau_A)$ of (102)–(103). For every $0\le j\le k\le n$, let $a_{nk}>0$ and $L_j\in\mathcal L(A^k)$ be defined as in (102) and (103), and recall that $d_{n-k}=\dim\operatorname{Sym}^{n-k}(ABE)$. Then
--   $$\frac1{d_{n-k}}\le a_{nk}\le1,\qquad(116)$$
--   and
--   $$\|L_j\|_\infty\le\binom kj d_A^{j/2}\Big(\frac1{a_{nk}}\int_{\mathcal P_{ABE}(\tau_A)}F_{\hat\phi}^{\,n-j}(1-F_{\hat\phi})^jd\hat\phi\Big)^{1/2}.\qquad(117)$$
--
--   Differences from the source:
--   - encoding: integrals over 𝒫_ABE(τ_A) with the measure dφ̂ of (98) → integrals ∫ f((𝟙 ⊗ U)φ̂_0) dU against a Haar measure on U(BE), for every reference φ̂_0 ∈ 𝒫_ABE(τ_A); reason: this is definition (98) verbatim; the paper notes it is independent of φ̂_0, so stating it for every φ̂_0 is the same
--   - encoding: a_nk and L_j defined with an arbitrary fixed ψ̂ ∈ 𝒫_ABE(τ_A) → `aCoef`/`LCoef` take ψ̂ as an argument and the statement holds for every ψ̂ ∈ 𝒫_ABE(τ_A); reason: the paper fixes an arbitrary ψ̂ and shows the quantities do not depend on it (102), (105)
--   - encoding: E ≃ AB, ABE → E = Fin d_A × Fin d_B, ABE indexed by Fin d_A × (Fin d_B × (Fin d_A × Fin d_B)) (R = BE); reason: Section 5.2 setup, p. 22
--   - encoding: the normalized Haar (unitarily invariant) measure dφ on pure states / dU on U(·) → any probability measure with the invariance property (`IsUniformPure`, `IsHaarUnitary`); reason: these invariant probability measures exist and are unique, so quantifying over them is the same as using the Haar measure
--   - encoding: ‖L_j‖_∞, d_A^{j/2} → the published Schatten norm at p = ⊤ (operator norm); a real power; reason: same quantities
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Lemma 8, p. 30

import Mathlib
import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Lemma 8** (arXiv:2609.40343v1, Lemma 8, p. 30). Let `A = ℂ^{d_A}`, `B = ℂ^{d_B}`, `E ≃ AB`,
integrals over `𝒫_{ABE}(τ_A)` as in (98) (Haar `dU` on `U(BE)`, reference `φ̂_0`), and `a_{nk}`,
`L_j` as in (102)-(103) for a fixed `ψ̂ ∈ 𝒫_{ABE}(τ_A)`, `F_φ̂ = |⟨φ̂|ψ̂⟩|²`,
`d_{n-k} = dim Sym^{n-k}(ABE)`. For every `0 ≤ j ≤ k ≤ n`,
`1/d_{n-k} ≤ a_{nk} ≤ 1` (116) and
`‖L_j‖_∞ ≤ C(k,j) d_A^{j/2} ((1/a_{nk}) ∫ F_φ̂^{n-j}(1 - F_φ̂)^j dφ̂)^{1/2}` (117). -/
theorem lemma_8 (dA dB n k j : ℕ) (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) (hjk : j ≤ k) (hkn : k ≤ n)
    (μU : Measure (Matrix.unitaryGroup (Fin dB × (Fin dA × Fin dB)) ℂ)) (hμU : IsHaarUnitary μU)
    (φ0 ψ : Fin dA × (Fin dB × (Fin dA × Fin dB)) → ℂ) (hφ0 : IsPurifTau φ0) (hψ : IsPurifTau ψ) :
    1 / (symDim (dA * dB * (dA * dB)) (n - k) : ℝ) ≤ aCoef μU φ0 ψ n k ∧
      aCoef μU φ0 ψ n k ≤ 1 ∧
      WHMultiplicativity.schattenNorm ⊤ (LCoef μU φ0 ψ n k j) ≤
        (Nat.choose k j : ℝ) * (dA : ℝ) ^ ((j : ℝ) / 2) *
          Real.sqrt ((aCoef μU φ0 ψ n k)⁻¹ *
            ∫ U, fid ψ (liftU U φ0) ^ (n - j) * (1 - fid ψ (liftU U φ0)) ^ j ∂μU) := by sorry

end DeFinettiAnyDist
