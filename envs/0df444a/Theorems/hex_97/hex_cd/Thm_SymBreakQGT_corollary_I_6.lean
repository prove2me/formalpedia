-- Prove2me | Theorems.hex_97.hex_cd.Thm_SymBreakQGT_corollary_I_6
-- name    : SymBreakQGT.corollary_I_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:42.550964+00:00
-- url     : https://prove2.me/theorems/97cdb25b-614e-5b6e-a865-4c23fa838a30
-- title:
--   Corollary I.6 — rate-scaled unitary-orbit QLAN with errors O(n^{−1/2+κ})
-- statement:
--   **Corollary I.6** (rate-scaled unitary-orbit QLAN; arXiv:2609.11926v3, SM p. 49). Fix `r > 0`, put
--   `m_n = ⌊rn⌋`, `r_n = m_n/n` and `ρ^{(r)}_{Z,n} = (U_{m_n}(√r_n Z) ρ₀ U_{m_n}(√r_n Z)†)^{⊗m_n}` (I.50).
--   Fix `β ∈ [0, 1/12)` and `6β < κ < 1/2`. There are channels `T^{(r)}_n : T₁(H^{⊗m_n}) → T₁(F_hor)`,
--   `S^{(r)}_n : T₁(F_hor) → T₁(H^{⊗m_n})` (I.51) with
--   `sup_{‖Z‖ ≤ n^β} ‖T^{(r)}_n(ρ^{(r)}_{Z,n}) − Φ_{√r Z}‖₁ = O(n^{−1/2+κ})` and
--   `sup_{‖Z‖ ≤ n^β} ‖ρ^{(r)}_{Z,n} − S^{(r)}_n(Φ_{√r Z})‖₁ = O(n^{−1/2+κ})` (I.52).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: the eigenvalue decomposition ρ = Σ μ_k|k⟩⟨k| (non-unique for degenerate spectra) → every eigen-decomposition (μ, e) with IsEigenDecomp; reason: the paper's choice is arbitrary; the statement holds for each
--   - encoding: Z ∈ K_hor, F_hor = Γ_s(K_hor), Φ_Z → coordinates z_kl, (k,l) ∈ J = {μ_k > μ_l}, in the basis E_kl (I.33); F_hor is the |J|-mode Fock space; reason: (I.33)-(I.34) give the identification; ‖Z‖² = Σ|z_kl|²
--   - encoding: operators on a bosonic Fock space, trace norm, channels on trace-class operators → coefficient arrays in the number basis (M → ℕ), the published Dependency50.P33 traceSize (trace norm in ℝ≥0∞) and IsTraceClassChannel; reason: no energy cutoff; same objects
--   - encoding: an error O(n^{−1/2+κ}) → Asymptotics.IsBigO atTop (resp. ∃ C, ∀ᶠ n, error ≤ C n^{−1/2+κ}, the supremum over the parameter ball inside); reason: definition of O(·); the sup is bounded pointwise in the parameter, avoiding a real ⨆ of an unbounded set
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Corollary I.6, SM p. 49 (PDF 59)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_5c.hex_33.Def_SymBreakQGT_Gaussian
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Corollary I.6** (rate-scaled unitary-orbit QLAN; arXiv:2609.11926v3, SM p. 49). Fix `r > 0`, put
`m_n = ⌊rn⌋`, `r_n = m_n/n` and `ρ^{(r)}_{Z,n} = (U_{m_n}(√r_n Z) ρ₀ U_{m_n}(√r_n Z)†)^{⊗m_n}` (I.50).
Fix `β ∈ [0, 1/12)` and `6β < κ < 1/2`. There are channels `T^{(r)}_n : T₁(H^{⊗m_n}) → T₁(F_hor)`,
`S^{(r)}_n : T₁(F_hor) → T₁(H^{⊗m_n})` (I.51) with
`sup_{‖Z‖ ≤ n^β} ‖T^{(r)}_n(ρ^{(r)}_{Z,n}) − Φ_{√r Z}‖₁ = O(n^{−1/2+κ})` and
`sup_{‖Z‖ ≤ n^β} ‖ρ^{(r)}_{Z,n} − S^{(r)}_n(Φ_{√r Z})‖₁ = O(n^{−1/2+κ})` (I.52). -/
theorem corollary_I_6 {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e)
    (r : ℝ) (hr : 0 < r)
    (β κ : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) (1 / 12)) (hκ : 6 * β < κ) (hκ' : κ < 1 / 2) :
    ∃ (T : ∀ n : ℕ, Matrix (Fin ⌊r * n⌋₊ → d) (Fin ⌊r * n⌋₊ → d) ℂ →
          Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ)
      (S : ∀ n : ℕ, Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ →
          Matrix (Fin ⌊r * n⌋₊ → d) (Fin ⌊r * n⌋₊ → d) ℂ),
      (∀ n, QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClassChannel (T n)) ∧ (∀ n, QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClassChannel (S n)) ∧
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z : JMode μ → ℂ, khorNorm z ≤ (n : ℝ) ^ β →
        QAlgorithms.Papers.Independent.Dependency50.P33.traceSize (T n (rhoZnRate ρ₀ μ e r z n) - PhiZ μ ((Real.sqrt r : ℂ) • z)) ≤
            ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ) + κ)) ∧
        QAlgorithms.Papers.Independent.Dependency50.P33.traceSize (rhoZnRate ρ₀ μ e r z n - S n (PhiZ μ ((Real.sqrt r : ℂ) • z))) ≤
            ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ) + κ)) := by sorry

end SymBreakQGT
