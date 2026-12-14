-- Prove2me | Theorems.hex_6d.hex_2f.Thm_SymBreakQGT_inequality_E_51
-- name    : SymBreakQGT.inequality_E_51
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:04:03.649724+00:00
-- url     : https://prove2.me/theorems/6d2fc510-fc49-5dca-8ef4-76f574a951ee
-- title:
--   Inequality (E.51) — Re Q^q_ρ ≤ Q^{1/2}_ρ for every q ∈ [0,1], hence Q^q_σ ≤ Q^{1/2}_σ for U(1) (Eq. (27))
-- statement:
--   **Inequality (E.51)** (arXiv:2609.11926v3, Appendix E 3, SM p. 29). For a smooth family of states
--   and every `q ∈ [0, 1]`, `Re Q^q_ρ ≤ Q^{1/2}_ρ`, where `Re Q = (Q + Qᵀ)/2` (A.22); hence, for `U(1)`,
--   `Q^q_σ ≤ Q^{1/2}_σ` (Eq. (27)).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: Q^q_ρ := q(1−q)F^{f_q}_ρ for q ∈ (0,1), extended to q = 0, 1 by continuity → the regularized closed form (A.35) on [0, 1] (QGT); reason: equals q(1−q)F^{f_q} on (0,1) and the limits (A.36) at the endpoints; same tensors
--   - encoding: matrix inequality A ≥ B in the positive-semidefinite order → (A − B).PosSemidef over ℂ (complex test vectors); reason: Loewner order on complex Hermitian matrices; same relation
--   - encoding: G = U(1) with U(e^{iθ}) = e^{−iHθ} → Mathlib's Circle; the QGT is taken along the tangent vector of θ ↦ e^{iθ} at 0 (thetaTangent); reason: the coordinate θ of (E.1)
--   - encoding: Re Q^q_ρ = (Q + Qᵀ)/2 (A.22) → entrywise real part; reason: equal for Hermitian Q
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Inequality (E.51) (Appendix E 3, SM p. 29), SM p. 29 (PDF 39)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT
import Definitions.hex_49.hex_48.Def_SymBreakQGT_Examples

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Inequality (E.51)** (arXiv:2609.11926v3, Appendix E 3, SM p. 29). For a smooth family of states
and every `q ∈ [0, 1]`, `Re Q^q_ρ ≤ Q^{1/2}_ρ`, where `Re Q = (Q + Qᵀ)/2` (A.22); hence, for `U(1)`,
`Q^q_σ ≤ Q^{1/2}_σ` (Eq. (27)). -/
theorem inequality_E_51 :
    (∀ {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Θ : Set (ι → ℝ)) (hΘ : IsOpen Θ)
      (ρθ : (ι → ℝ) → Matrix d d ℂ),
      ContDiffOn ℝ ∞ (fun θ (i j : d) => ρθ θ i j) Θ → (∀ θ ∈ Θ, IsState (ρθ θ)) →
      ∀ θ₀ ∈ Θ, ∀ q ∈ Set.Icc (0 : ℝ) 1,
        (QGT (1 / 2) (ρθ θ₀) (familyTangent ρθ θ₀) -
          (QGT q (ρθ θ₀) (familyTangent ρθ θ₀)).map (fun z => (z.re : ℂ))).PosSemidef) ∧
    (∀ {d : Type} [Fintype d] [DecidableEq d] (U : Circle → Matrix d d ℂ), IsUnitaryRep U →
      MDifferentiable (𝓡 1) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j) →
      ∀ σ : Matrix d d ℂ, IsState σ → ∀ q ∈ Set.Icc (0 : ℝ) 1,
        (scalarQGT U σ q).re ≤ (scalarQGT U σ (1 / 2)).re) := by sorry

end SymBreakQGT
