-- Prove2me | Theorems.hex_4c.hex_4f.Thm_DeFinettiAnyDist_lemma_6
-- name    : DeFinettiAnyDist.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:16.933975+00:00
-- url     : https://prove2.me/theorems/4c4fccc5-9ccb-525b-b328-8d52c6b432c8
-- title:
--   Lemma 6 — constrained Haar moment over purifications of $\tau_A$
-- statement:
--   **Lemma 6.** Let $A=\mathbb C^{d_A}$, $B=\mathbb C^{d_B}$, $E\simeq AB$, and let $d\hat\phi$ be the measure (98) on $\mathcal P_{ABE}(\tau_A)$: the Haar measure $dU$ on $U(BE)$ pushed through $U\mapsto(\mathbb 1_A\otimes U)\hat\phi_0(\mathbb 1_A\otimes U)^\dagger$, for any reference $\hat\phi_0\in\mathcal P_{ABE}(\tau_A)$. For $m\in\mathbb N$, let $P^{(m)}_{\mathrm{sym}}$ be the projection onto $\operatorname{Sym}^m(ABE)$, and $K_{A^m}:=(\operatorname{Tr}_{(BE)^m}P^{(m)}_{\mathrm{sym}})^{-1}$. Then
--   $$\int_{\mathcal P_{ABE}(\tau_A)}|\hat\phi\rangle\langle\hat\phi|^{\otimes m}d\hat\phi=d_A^{-m}(K_{A^m}\otimes\mathbb 1_{(BE)^m})P^{(m)}_{\mathrm{sym}}=d_A^{-m}P^{(m)}_{\mathrm{sym}}(K_{A^m}\otimes\mathbb 1_{(BE)^m}).\qquad(99)$$
--
--   Differences from the source:
--   - encoding: integrals over 𝒫_ABE(τ_A) with the measure dφ̂ of (98) → integrals ∫ f((𝟙 ⊗ U)φ̂_0) dU against a Haar measure on U(BE), for every reference φ̂_0 ∈ 𝒫_ABE(τ_A); reason: this is definition (98) verbatim; the paper notes it is independent of φ̂_0, so stating it for every φ̂_0 is the same
--   - encoding: E ≃ AB, ABE → E = Fin d_A × Fin d_B, ABE indexed by Fin d_A × (Fin d_B × (Fin d_A × Fin d_B)) (R = BE); reason: Section 5.2 setup, p. 22
--   - encoding: the normalized Haar (unitarily invariant) measure dφ on pure states / dU on U(·) → any probability measure with the invariance property (`IsUniformPure`, `IsHaarUnitary`); reason: these invariant probability measures exist and are unique, so quantifying over them is the same as using the Haar measure
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Lemma 6, p. 27

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Lemma 6** (arXiv:2609.40343v1, Lemma 6, p. 27). Let `A = ℂ^{d_A}`, `B = ℂ^{d_B}`,
`E ≃ AB` and `R = BE` (index `Fin d_B × (Fin d_A × Fin d_B)`). For `m ∈ ℕ` let `P^{(m)}_sym` be the
projection onto `Sym^m(ABE)` and `K_{A^m} := (Tr_{(BE)^m} P^{(m)}_sym)^{-1}`. Then, with `dφ̂` the
measure (98) on `𝒫_{ABE}(τ_A)` (Haar measure `dU` on `U(BE)` pushed forward through
`U ↦ (𝟙_A ⊗ U)φ̂_0(𝟙_A ⊗ U)†`, for any reference `φ̂_0 ∈ 𝒫_{ABE}(τ_A)`),
`∫_{𝒫_{ABE}(τ_A)} |φ̂⟩⟨φ̂|^{⊗m} dφ̂ = d_A^{-m}(K_{A^m} ⊗ 𝟙_{(BE)^m}) P^{(m)}_sym
  = d_A^{-m} P^{(m)}_sym (K_{A^m} ⊗ 𝟙_{(BE)^m})` (99). -/
theorem lemma_6 (dA dB m : ℕ)
    (μU : Measure (Matrix.unitaryGroup (Fin dB × (Fin dA × Fin dB)) ℂ)) (hμU : IsHaarUnitary μU)
    (φ0 : Fin dA × (Fin dB × (Fin dA × Fin dB)) → ℂ) (hφ0 : IsPurifTau φ0) :
    matInt μU (fun U => tpow m (proj (liftU U φ0))) =
        (((dA : ℂ) ^ m)⁻¹) • (kronSitesProd (KOp (Fin dA) (Fin dB × (Fin dA × Fin dB)) m) 1 *
          symProj (Fin dA × (Fin dB × (Fin dA × Fin dB))) m) ∧
      (((dA : ℂ) ^ m)⁻¹) • (kronSitesProd (KOp (Fin dA) (Fin dB × (Fin dA × Fin dB)) m) 1 *
          symProj (Fin dA × (Fin dB × (Fin dA × Fin dB))) m) =
        (((dA : ℂ) ^ m)⁻¹) • (symProj (Fin dA × (Fin dB × (Fin dA × Fin dB))) m *
          kronSitesProd (KOp (Fin dA) (Fin dB × (Fin dA × Fin dB)) m) 1) := by sorry

end DeFinettiAnyDist
