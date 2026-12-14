-- Prove2me | Theorems.hex_5e.hex_99.Thm_SymBreakQGT_proposition_A_2
-- name    : SymBreakQGT.proposition_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:00:28.436577+00:00
-- url     : https://prove2.me/theorems/5e99f824-abf1-58d9-8436-891d2292dd70
-- title:
--   Proposition A.2 — F^{f_q}_{ρ_θ} ≥ F^{f_q}_{ℰ(ρ_θ)} (q ∈ (0,1)) and Q^q_{ρ_θ} ≥ Q^q_{ℰ(ρ_θ)} (q ∈ [0,1]) for smooth families, any rank
-- statement:
--   **Proposition A.2** (arXiv:2609.11926v3, SM p. 8). Let `q ∈ (0, 1)` and let `ρ_θ` be a smooth
--   state family on an open parameter domain `Θ ⊆ ℝ^p`. Under any parameter-independent quantum
--   channel `ℰ`, `F^{f_q}_{ρ_θ} ≥ F^{f_q}_{ℰ(ρ_θ)}` for every `θ ∈ Θ` (A.70), and, by continuous extension,
--   `Q^q_{ρ_θ} ≥ Q^q_{ℰ(ρ_θ)}` for every `q ∈ [0, 1]` (A.71). States may be rank-deficient.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: quantum channels (CPTP maps) on finite-dimensional systems → ℂ-linear maps with the published WildeQIT.EntBreaking.IsQuantumChannel (CP and TP); reason: standard definition; no condition added
--   - encoding: Moore–Penrose quadratic form (A.9)-(A.10) in an eigenbasis of ρ → fqForm in Mathlib's eigenvector basis; reason: the value ⟨A, (J^{f_q}_ρ)⁺B⟩ does not depend on the basis
--   - encoding: Q^q_ρ := q(1−q)F^{f_q}_ρ for q ∈ (0,1), extended to q = 0, 1 by continuity → the regularized closed form (A.35) on [0, 1] (QGT); reason: equals q(1−q)F^{f_q} on (0,1) and the limits (A.36) at the endpoints; same tensors
--   - encoding: matrix inequality A ≥ B in the positive-semidefinite order → (A − B).PosSemidef over ℂ (complex test vectors); reason: Loewner order on complex Hermitian matrices; same relation
--   - encoding: smooth state family on an open Θ ⊂ ℝ^p → ContDiffOn ℝ ∞ on open Θ ⊆ ℝ^ι, states on Θ, tangents by fderiv; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Proposition A.2, SM p. 8 (PDF 18)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Proposition A.2** (arXiv:2609.11926v3, SM p. 8). Let `q ∈ (0, 1)` and let `ρ_θ` be a smooth
state family on an open parameter domain `Θ ⊆ ℝ^p`. Under any parameter-independent quantum
channel `ℰ`, `F^{f_q}_{ρ_θ} ≥ F^{f_q}_{ℰ(ρ_θ)}` for every `θ ∈ Θ` (A.70), and, by continuous extension,
`Q^q_{ρ_θ} ≥ Q^q_{ℰ(ρ_θ)}` for every `q ∈ [0, 1]` (A.71). States may be rank-deficient. -/
theorem proposition_A_2 {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Θ : Set (ι → ℝ)) (hΘ : IsOpen Θ)
    (ρθ : (ι → ℝ) → Matrix d d ℂ)
    (hsmooth : ContDiffOn ℝ ∞ (fun θ (i j : d) => ρθ θ i j) Θ)
    (hstate : ∀ θ ∈ Θ, IsState (ρθ θ))
    (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (hℰ : WildeQIT.EntBreaking.IsQuantumChannel ℰ) :
    (∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Θ,
      (fqQFI q (ρθ θ) (familyTangent ρθ θ) -
        fqQFI q (ℰ (ρθ θ)) (familyTangent (fun θ' => ℰ (ρθ θ')) θ)).PosSemidef) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Θ,
      (QGT q (ρθ θ) (familyTangent ρθ θ) -
        QGT q (ℰ (ρθ θ)) (familyTangent (fun θ' => ℰ (ρθ θ')) θ)).PosSemidef) := by sorry

end SymBreakQGT
