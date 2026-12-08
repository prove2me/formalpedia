-- Prove2me | Theorems.hex_a2.hex_5c.Thm_DeFinettiAnyDist_lemma_5
-- name    : DeFinettiAnyDist.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:32.383625+00:00
-- url     : https://prove2.me/theorems/a25c8629-e4b3-56f5-9e3f-b5f4c9341ea9
-- title:
--   Lemma 5 — expectations of functions of $\phi_A$ under $\mu_n$ do not depend on $\Psi^{(n)}$
-- statement:
--   **Lemma 5.** Let $A$ and $R$ be finite-dimensional Hilbert spaces with $1\le d_A\le d_R$. For any $n\in\mathbb N$ and symmetric pure state $|\Psi^{(n)}\rangle\in\operatorname{Sym}^n(AR)$ satisfying $\Psi^{(n)}_{A^n}=\tau_A^{\otimes n}$, consider the measure $\mu_n$ on the set of pure states $|\phi\rangle_{AR}$ defined by $d\mu_n(\phi):=d_n\langle\phi|^{\otimes n}\Psi^{(n)}|\phi\rangle^{\otimes n}d\phi$ (78), with $d\phi$ the normalized Haar measure on pure states of $AR$ and $d_n=\dim\operatorname{Sym}^n(AR)$. Then for any bounded measurable (complex-valued) function $f$ of the reduced state $\phi_A=\operatorname{Tr}_R|\phi\rangle\langle\phi|_{AR}$,
--   $$\int f(\phi_A)\,d\mu_n(\phi)=d_n\int f(\phi_A)\,|\langle\psi|\phi\rangle|^{2n}d\phi,\qquad(79)$$
--   where $|\psi\rangle_{AR}$ can be any fixed pure state satisfying $\psi_A=\tau_A$.
--
--   Differences from the source:
--   - encoding: the normalized Haar (unitarily invariant) measure dφ on pure states / dU on U(·) → any probability measure with the invariance property (`IsUniformPure`, `IsHaarUnitary`); reason: these invariant probability measures exist and are unique, so quantifying over them is the same as using the Haar measure
--   - encoding: f a bounded measurable function of φ_A → f : Matrix → ℂ, measurable for the entrywise Borel structure, with ‖f X‖ ≤ C for all X; reason: complex values cover the real case; the operator-valued case follows entrywise
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Lemma 5, p. 23

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Lemma 5** (arXiv:2609.40343v1, Lemma 5, p. 23). Let `A = ℂ^{d_A}`, `R = ℂ^{d_R}` with
`1 ≤ d_A ≤ d_R`. For any `n ∈ ℕ` and symmetric pure state `|Ψ^{(n)}⟩ ∈ Sym^n(AR)` with
`Ψ^{(n)}_{A^n} = τ_A^{⊗n}`, let `dμ_n(φ) := d_n ⟨φ|^{⊗n} Ψ^{(n)} |φ⟩^{⊗n} dφ` (78) (`dφ` the normalized
unitarily invariant measure on pure states of `AR`, `d_n = dim Sym^n(AR)`). Then for every bounded
measurable (complex-valued) function `f` of the reduced state `φ_A = Tr_R |φ⟩⟨φ|`,
`∫ f(φ_A) dμ_n(φ) = d_n ∫ f(φ_A) |⟨ψ|φ⟩|^{2n} dφ` (79), where `|ψ⟩_{AR}` is any pure state with
`ψ_A = τ_A`. -/
theorem lemma_5 (dA dR n : ℕ) (hdA : 1 ≤ dA) (hdim : dA ≤ dR)
    (Ψ : (Fin n → Fin dA × Fin dR) → ℂ) (hΨ : IsUnitVec Ψ) (hsym : IsSymVec Ψ)
    (hmarg : ptraceSitesR (proj Ψ) = tpow n (tau (Fin dA)))
    (μφ : Measure (Fin dA × Fin dR → ℂ)) (hμφ : IsUniformPure μφ)
    (f : Matrix (Fin dA) (Fin dA) ℂ → ℂ) (hf : Measurable f) (hfb : ∃ C, ∀ X, ‖f X‖ ≤ C)
    (ψ : Fin dA × Fin dR → ℂ) (hψ : IsPurifTau ψ) :
    ∫ φ, f (ptraceR (proj φ)) ∂(corMeasure μφ n (proj Ψ)) =
      (symDim (dA * dR) n : ℂ) * ∫ φ, f (ptraceR (proj φ)) * ((‖star φ ⬝ᵥ ψ‖ ^ (2 * n) : ℝ) : ℂ) ∂μφ := by sorry

end DeFinettiAnyDist
