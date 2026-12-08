-- Prove2me | Theorems.hex_bb.hex_4a.Thm_SymBreakQGT_theorem_H_1
-- name    : SymBreakQGT.theorem_H_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:08:07.602707+00:00
-- url     : https://prove2.me/theorems/bb4af422-b418-5a77-9957-a50843add72d
-- title:
--   Theorem H.1 — Gaussian shift models: channel convertibility ⇔ f_q-QFI inequalities ⇔ matrix condition (H.3) ⇔ Gaussian-channel convertibility
-- statement:
--   **Theorem H.1** (convertibility between Gaussian shift models; arXiv:2609.11926v3, SM pp. 33-34).
--   Let `Φ`, `Φ'` be `m`- and `m'`-mode Gaussian states with covariance matrices `σ`, `σ'` and symplectic
--   forms `Ω`, `Ω'`; for `C ∈ ℂ^{m×p}`, `C' ∈ ℂ^{m'×p}` let `G(Φ, C) = {Φ_{Cu}}_{u∈ℝ^p}`,
--   `G(Φ', C') = {Φ'_{C'u}}_{u∈ℝ^p}`. The following are equivalent:
--   (i) there is a quantum channel `ℰ` (independent of `u`) with `ℰ(Φ_{Cu}) = Φ'_{C'u}` for all `u`;
--   (ii) `F^{f_q}_{Φ,C} ≥ F^{f_q}_{Φ',C'}` for all `q ∈ (0, 1)` (H.1); equivalently
--   (ii') `Kᵀ(σ − itΩ)⁻¹K ≥ K'ᵀ(σ' − itΩ')⁻¹K'` for all `t ∈ (−1, 1)` (H.2), `K`, `K'` from (G.8);
--   (iii) there is a real `X ∈ ℝ^{2m'×2m}` with `XK = K'` and `σ' + iΩ' ≥ X(σ + iΩ)Xᵀ` (H.3);
--   (iv) there is a Gaussian channel `ℰ_G` with `ℰ_G(Φ_{Cu}) = Φ'_{C'u}` for all `u`.
--
--   Differences from the source:
--   - encoding: operators on a bosonic Fock space, trace norm, channels on trace-class operators → coefficient arrays in the number basis (M → ℕ), the published Dependency50.P33 traceSize (trace norm in ℝ≥0∞) and IsTraceClassChannel; reason: no energy cutoff; same objects
--   - encoding: Gaussian state with displacement vector and covariance matrix σ (σ + iΩ ≥ 0) → gaussState σ m: the operator with characteristic function exp(iξᵀm − ¼ξᵀσξ) (Weyl inversion), with IsPhysicalCov σ; reason: a Gaussian state is determined by its first and second moments
--   - reading: F^{f_q}_{Φ,C}, the f_q-QFI of the Gaussian shift model (G.31) → the closed form 2Kᵀ(σ − itΩ)⁻¹K, t = 2q − 1, of (G.34); reason: the paper derives (G.34) for every Gaussian shift model; the infinite-dimensional f_q-QFI is not available in the library
--   - encoding: m, m′ ≥ 1 modes → mode index types M, M′ finite and nonempty; reason: m ∈ ℤ≥1 (Appendix F)
--   - encoding: the conditions (i)-(iv) and the equivalent form (H.2) of (ii) → List.TFAE of five statements; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Theorem H.1, SM p. 33 (PDF 43)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_5c.hex_33.Def_SymBreakQGT_Gaussian

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Theorem H.1** (convertibility between Gaussian shift models; arXiv:2609.11926v3, SM pp. 33-34).
Let `Φ`, `Φ'` be `m`- and `m'`-mode Gaussian states with covariance matrices `σ`, `σ'` and symplectic
forms `Ω`, `Ω'`; for `C ∈ ℂ^{m×p}`, `C' ∈ ℂ^{m'×p}` let `G(Φ, C) = {Φ_{Cu}}_{u∈ℝ^p}`,
`G(Φ', C') = {Φ'_{C'u}}_{u∈ℝ^p}`. The following are equivalent:
(i) there is a quantum channel `ℰ` (independent of `u`) with `ℰ(Φ_{Cu}) = Φ'_{C'u}` for all `u`;
(ii) `F^{f_q}_{Φ,C} ≥ F^{f_q}_{Φ',C'}` for all `q ∈ (0, 1)` (H.1); equivalently
(ii') `Kᵀ(σ − itΩ)⁻¹K ≥ K'ᵀ(σ' − itΩ')⁻¹K'` for all `t ∈ (−1, 1)` (H.2), `K`, `K'` from (G.8);
(iii) there is a real `X ∈ ℝ^{2m'×2m}` with `XK = K'` and `σ' + iΩ' ≥ X(σ + iΩ)Xᵀ` (H.3);
(iv) there is a Gaussian channel `ℰ_G` with `ℰ_G(Φ_{Cu}) = Φ'_{C'u}` for all `u`. -/
theorem theorem_H_1 {M M' : Type} [Fintype M] [DecidableEq M] [Nonempty M] [Fintype M'] [DecidableEq M']
    [Nonempty M'] {ι : Type} [Fintype ι]
    (σ : Matrix (M × Fin 2) (M × Fin 2) ℝ) (m : M × Fin 2 → ℝ)
    (σ' : Matrix (M' × Fin 2) (M' × Fin 2) ℝ) (m' : M' × Fin 2 → ℝ)
    (Φ : Matrix (M → ℕ) (M → ℕ) ℂ) (Φ' : Matrix (M' → ℕ) (M' → ℕ) ℂ)
    (hΦ : IsGaussianState Φ σ m) (hΦ' : IsGaussianState Φ' σ' m')
    (C : Matrix M ι ℂ) (C' : Matrix M' ι ℂ) :
    List.TFAE
      [ ∃ ℰ : Matrix (M → ℕ) (M → ℕ) ℂ → Matrix (M' → ℕ) (M' → ℕ) ℂ,
          QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClassChannel ℰ ∧
          ∀ u : ι → ℝ, ℰ (dispState (C *ᵥ fun i => (u i : ℂ)) Φ) =
            dispState (C' *ᵥ fun i => (u i : ℂ)) Φ',
        ∀ q ∈ Set.Ioo (0 : ℝ) 1,
          (gaussFqQFI σ (realK C) q - gaussFqQFI σ' (realK C') q).PosSemidef,
        ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
          (((realK C).map (fun x : ℝ => (x : ℂ)))ᵀ * (σ.map (fun x : ℝ => (x : ℂ)) - (Complex.I * (t : ℂ)) •
              (symplecticForm M).map (fun x : ℝ => (x : ℂ)))⁻¹ * (realK C).map (fun x : ℝ => (x : ℂ)) -
            ((realK C').map (fun x : ℝ => (x : ℂ)))ᵀ * (σ'.map (fun x : ℝ => (x : ℂ)) - (Complex.I * (t : ℂ)) •
              (symplecticForm M').map (fun x : ℝ => (x : ℂ)))⁻¹ * (realK C').map (fun x : ℝ => (x : ℂ))).PosSemidef,
        ∃ X : Matrix (M' × Fin 2) (M × Fin 2) ℝ, X * realK C = realK C' ∧
          (σ'.map (fun x : ℝ => (x : ℂ)) + Complex.I • (symplecticForm M').map (fun x : ℝ => (x : ℂ)) -
            X.map (fun x : ℝ => (x : ℂ)) * (σ.map (fun x : ℝ => (x : ℂ)) + Complex.I • (symplecticForm M).map (fun x : ℝ => (x : ℂ))) *
              (X.map (fun x : ℝ => (x : ℂ)))ᵀ).PosSemidef,
        ∃ (ℰG : Matrix (M → ℕ) (M → ℕ) ℂ → Matrix (M' → ℕ) (M' → ℕ) ℂ)
          (X : Matrix (M' × Fin 2) (M × Fin 2) ℝ) (Y : Matrix (M' × Fin 2) (M' × Fin 2) ℝ)
          (l : M' × Fin 2 → ℝ), IsGaussianChannel ℰG X Y l ∧
          ∀ u : ι → ℝ, ℰG (dispState (C *ᵥ fun i => (u i : ℂ)) Φ) =
            dispState (C' *ᵥ fun i => (u i : ℂ)) Φ' ] := by sorry

end SymBreakQGT
