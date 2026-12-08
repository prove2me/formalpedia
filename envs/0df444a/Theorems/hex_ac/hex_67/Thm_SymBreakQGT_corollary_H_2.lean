-- Prove2me | Theorems.hex_ac.hex_67.Thm_SymBreakQGT_corollary_H_2
-- name    : SymBreakQGT.corollary_H_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:07:53.40043+00:00
-- url     : https://prove2.me/theorems/ac6792cc-c5b9-5e2c-b22e-5fe8657471c4
-- title:
--   Corollary H.2 — Gaussian post-processing: Λ′_G = ℰ ∘ Λ_G for a channel ℰ iff for a Gaussian channel ℰ_G
-- statement:
--   **Corollary H.2** (Gaussian post-processing; arXiv:2609.11926v3, SM p. 34). Let `Λ_G` be an
--   `m`-mode-input `s`-mode-output Gaussian channel and `Λ'_G` an `m`-mode-input `s'`-mode-output
--   Gaussian channel. The following are equivalent: (I) there is a quantum channel `ℰ` with
--   `Λ'_G = ℰ ∘ Λ_G`; (II) there is a Gaussian channel `ℰ_G` with `Λ'_G = ℰ_G ∘ Λ_G`. Channels are maps on
--   trace-class operators; the identities are required on every trace-class input.
--
--   Differences from the source:
--   - encoding: operators on a bosonic Fock space, trace norm, channels on trace-class operators → coefficient arrays in the number basis (M → ℕ), the published Dependency50.P33 traceSize (trace norm in ℝ≥0∞) and IsTraceClassChannel; reason: no energy cutoff; same objects
--   - encoding: Gaussian channel (X, Y, l) → IsGaussianChannel: channel acting on characteristic functions by χ ↦ χ(Xᵀ·)e^{iξᵀl − ξᵀYξ/4}, with (F.8); reason: equivalent to (F.9) on Gaussian states
--   - encoding: Λ′_G = ℰ ∘ Λ_G → equality on every trace-class input; reason: channels are maps on T₁
--   - encoding: m-, s- and s′-mode systems (m ∈ ℤ≥1 modes, Appendix F) → mode index types M, S, S′ finite and nonempty; reason: Appendix F fixes m ≥ 1 modes for every Gaussian system
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Corollary H.2, SM p. 34 (PDF 44)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_5c.hex_33.Def_SymBreakQGT_Gaussian

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Corollary H.2** (Gaussian post-processing; arXiv:2609.11926v3, SM p. 34). Let `Λ_G` be an
`m`-mode-input `s`-mode-output Gaussian channel and `Λ'_G` an `m`-mode-input `s'`-mode-output
Gaussian channel. The following are equivalent: (I) there is a quantum channel `ℰ` with
`Λ'_G = ℰ ∘ Λ_G`; (II) there is a Gaussian channel `ℰ_G` with `Λ'_G = ℰ_G ∘ Λ_G`. Channels are maps on
trace-class operators; the identities are required on every trace-class input. -/
theorem corollary_H_2 {M S S' : Type} [Fintype M] [DecidableEq M] [Nonempty M] [Fintype S]
    [DecidableEq S] [Nonempty S] [Fintype S'] [DecidableEq S'] [Nonempty S']
    (Λ : Matrix (M → ℕ) (M → ℕ) ℂ → Matrix (S → ℕ) (S → ℕ) ℂ)
    (Λ' : Matrix (M → ℕ) (M → ℕ) ℂ → Matrix (S' → ℕ) (S' → ℕ) ℂ)
    (hΛ : ∃ X Y l, IsGaussianChannel Λ X Y l) (hΛ' : ∃ X Y l, IsGaussianChannel Λ' X Y l) :
    (∃ ℰ : Matrix (S → ℕ) (S → ℕ) ℂ → Matrix (S' → ℕ) (S' → ℕ) ℂ,
        QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClassChannel ℰ ∧
        ∀ ρ, QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClass ρ → Λ' ρ = ℰ (Λ ρ)) ↔
      (∃ ℰG : Matrix (S → ℕ) (S → ℕ) ℂ → Matrix (S' → ℕ) (S' → ℕ) ℂ, ∃ X Y l,
        IsGaussianChannel ℰG X Y l ∧
        ∀ ρ, QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClass ρ → Λ' ρ = ℰG (Λ ρ)) := by sorry

end SymBreakQGT
