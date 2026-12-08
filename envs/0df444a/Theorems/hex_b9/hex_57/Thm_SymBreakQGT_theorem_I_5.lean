-- Prove2me | Theorems.hex_b9.hex_57.Thm_SymBreakQGT_theorem_I_5
-- name    : SymBreakQGT.theorem_I_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:52.313627+00:00
-- url     : https://prove2.me/theorems/b957c257-2598-5acf-9111-845258ed6178
-- title:
--   Theorem I.5 — unitary-orbit QLAN: channels T_n, S_n with sup_{‖Z‖≤n^β} trace-norm errors O(n^{−1/2+κ}) in both directions
-- statement:
--   **Theorem I.5** (unitary-orbit QLAN; arXiv:2609.11926v3, SM p. 49). Let `ρ₀` be any density matrix
--   on a finite-dimensional space (any rank, any degeneracy), with eigen-decomposition
--   `ρ₀ = Σ μ_k |e_k⟩⟨e_k|`, `ρ_{Z,n}` the finite model (I.29) and `Φ_Z = D(Z)Φ₀D(Z)†` the limit model on
--   `F_hor = Γ_s(K_hor)` (Definition I.4). Fix `β ∈ [0, 1/12)` and `κ` with `6β < κ < 1/2`. Then there are
--   quantum channels `T_n : T₁(H^{⊗n}) → T₁(F_hor)`, `S_n : T₁(F_hor) → T₁(H^{⊗n})` (I.48) with
--   `sup_{‖Z‖ ≤ n^β} ‖T_n(ρ_{Z,n}) − Φ_Z‖₁ = O(n^{−1/2+κ})` and
--   `sup_{‖Z‖ ≤ n^β} ‖ρ_{Z,n} − S_n(Φ_Z)‖₁ = O(n^{−1/2+κ})` (I.49).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: the eigenvalue decomposition ρ = Σ μ_k|k⟩⟨k| (non-unique for degenerate spectra) → every eigen-decomposition (μ, e) with IsEigenDecomp; reason: the paper's choice is arbitrary; the statement holds for each
--   - encoding: Z ∈ K_hor, F_hor = Γ_s(K_hor), Φ_Z → coordinates z_kl, (k,l) ∈ J = {μ_k > μ_l}, in the basis E_kl (I.33); F_hor is the |J|-mode Fock space; reason: (I.33)-(I.34) give the identification; ‖Z‖² = Σ|z_kl|²
--   - encoding: operators on a bosonic Fock space, trace norm, channels on trace-class operators → coefficient arrays in the number basis (M → ℕ), the published Dependency50.P33 traceSize (trace norm in ℝ≥0∞) and IsTraceClassChannel; reason: no energy cutoff; same objects
--   - encoding: an error O(n^{−1/2+κ}) → Asymptotics.IsBigO atTop (resp. ∃ C, ∀ᶠ n, error ≤ C n^{−1/2+κ}, the supremum over the parameter ball inside); reason: definition of O(·); the sup is bounded pointwise in the parameter, avoiding a real ⨆ of an unbounded set
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Theorem I.5, SM p. 49 (PDF 59)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_5c.hex_33.Def_SymBreakQGT_Gaussian
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Theorem I.5** (unitary-orbit QLAN; arXiv:2609.11926v3, SM p. 49). Let `ρ₀` be any density matrix
on a finite-dimensional space (any rank, any degeneracy), with eigen-decomposition
`ρ₀ = Σ μ_k |e_k⟩⟨e_k|`, `ρ_{Z,n}` the finite model (I.29) and `Φ_Z = D(Z)Φ₀D(Z)†` the limit model on
`F_hor = Γ_s(K_hor)` (Definition I.4). Fix `β ∈ [0, 1/12)` and `κ` with `6β < κ < 1/2`. Then there are
quantum channels `T_n : T₁(H^{⊗n}) → T₁(F_hor)`, `S_n : T₁(F_hor) → T₁(H^{⊗n})` (I.48) with
`sup_{‖Z‖ ≤ n^β} ‖T_n(ρ_{Z,n}) − Φ_Z‖₁ = O(n^{−1/2+κ})` and
`sup_{‖Z‖ ≤ n^β} ‖ρ_{Z,n} − S_n(Φ_Z)‖₁ = O(n^{−1/2+κ})` (I.49). -/
theorem theorem_I_5 {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e)
    (β κ : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) (1 / 12)) (hκ : 6 * β < κ) (hκ' : κ < 1 / 2) :
    ∃ (T : ∀ n : ℕ, Matrix (Fin n → d) (Fin n → d) ℂ → Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ)
      (S : ∀ n : ℕ, Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ → Matrix (Fin n → d) (Fin n → d) ℂ),
      (∀ n, QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClassChannel (T n)) ∧ (∀ n, QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClassChannel (S n)) ∧
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z : JMode μ → ℂ, khorNorm z ≤ (n : ℝ) ^ β →
        QAlgorithms.Papers.Independent.Dependency50.P33.traceSize (T n (rhoZn ρ₀ μ e z n) - PhiZ μ z) ≤
            ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ) + κ)) ∧
        QAlgorithms.Papers.Independent.Dependency50.P33.traceSize (rhoZn ρ₀ μ e z n - S n (PhiZ μ z)) ≤
            ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ) + κ)) := by sorry

end SymBreakQGT
