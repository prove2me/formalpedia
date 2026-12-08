-- Prove2me | Theorems.hex_76.hex_38.Thm_SymBreakQGT_proposition_A_3
-- name    : SymBreakQGT.proposition_A_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:04.614486+00:00
-- url     : https://prove2.me/theorems/7638d608-be87-53a6-86ff-6aae17ed1912
-- title:
--   Proposition A.3 — properties of Q^q: positivity, additivity, convexity, monotonicity, strong monotonicity, faithfulness for connected G
-- statement:
--   **Proposition A.3** (properties of `Q^q`; arXiv:2609.11926v3, SM p. 8). For the unitary models
--   of a compact Lie group `G` (differentiable projective representations, one basis `b` of `T_eG`):
--   (i) positivity `Q^q_ρ ≥ 0`; (ii) additivity `Q^q_{ρ⊗σ} = Q^q_ρ + Q^q_σ` (collective action
--   `U ⊗ U'`); (iii) convexity `Σ_k p_k Q^q_{ρ_k} ≥ Q^q_{Σ_k p_k ρ_k}`; (iv) monotonicity
--   `Q^q_ρ ≥ Q^q_{ℰ(ρ)}` for G-covariant channels; (v) strong monotonicity
--   `Q^q_ρ ≥ Σ_{k : p_k > 0} p_k Q^q_{ρ_k}` for G-covariant instruments, `p_k = Tr ℰ_k(ρ)`,
--   `ρ_k = ℰ_k(ρ)/p_k` — each for every `q ∈ [0, 1]`; (vi) faithfulness: if `G` is connected then for
--   every `q ∈ (0, 1)`, `Q^q_ρ = 0` iff `ρ` is G-symmetric. Distributions and instruments have
--   countably many outcomes.
--
--   Differences from the source:
--   - encoding: compact Lie group G → Group G with a smooth charted structure modelled on a finite-dimensional ℝ-space E (LieGroup 𝓘(ℝ, E) ∞ G) and CompactSpace G; reason: Mathlib's Lie groups; same class
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: U differentiable → MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d→d→ℂ) of the matrix entries of U; reason: differentiability of a matrix-valued map on a manifold
--   - reading: generators X_i = −i∂_iU(g(θ))|_{θ=0} in exponential coordinates g(θ) = exp(iΣθ_iA_i) → tangents of g ↦ U(g)ρU(g)† at e along an arbitrary basis b of T_eG (mfderiv), the same b for input and output; reason: Mathlib has no exponential map for abstract Lie groups; the vectors ∂_{θ_i}g(0) form a basis of T_eG and every basis arises; the orbit map ignores the projective phase
--   - encoding: Q^q_ρ := q(1−q)F^{f_q}_ρ for q ∈ (0,1), extended to q = 0, 1 by continuity → the regularized closed form (A.35) on [0, 1] (QGT); reason: equals q(1−q)F^{f_q} on (0,1) and the limits (A.36) at the endpoints; same tensors
--   - encoding: matrix inequality A ≥ B in the positive-semidefinite order → (A − B).PosSemidef over ℂ (complex test vectors); reason: Loewner order on complex Hermitian matrices; same relation
--   - encoding: quantum channels (CPTP maps) on finite-dimensional systems → ℂ-linear maps with the published WildeQIT.EntBreaking.IsQuantumChannel (CP and TP); reason: standard definition; no condition added
--   - reading: probability distributions {p_k}_k and instruments {ℰ_k}_k (index sets unspecified) → countable index types, sums as tsum (HasSum); reason: covers finite and countable outcome sets
--   - encoding: G-covariant instrument: CP, trace non-increasing, Σ_k ℰ_k trace preserving → IsCompletelyPositive (published), Tr ℰ_k(X) ≤ Tr X for X ≥ 0, HasSum of traces; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Proposition A.3, SM p. 8 (PDF 18)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Proposition A.3** (properties of `Q^q`; arXiv:2609.11926v3, SM p. 8). For the unitary models
of a compact Lie group `G` (differentiable projective representations, one basis `b` of `T_eG`):
(i) positivity `Q^q_ρ ≥ 0`; (ii) additivity `Q^q_{ρ⊗σ} = Q^q_ρ + Q^q_σ` (collective action
`U ⊗ U'`); (iii) convexity `Σ_k p_k Q^q_{ρ_k} ≥ Q^q_{Σ_k p_k ρ_k}`; (iv) monotonicity
`Q^q_ρ ≥ Q^q_{ℰ(ρ)}` for G-covariant channels; (v) strong monotonicity
`Q^q_ρ ≥ Σ_{k : p_k > 0} p_k Q^q_{ρ_k}` for G-covariant instruments, `p_k = Tr ℰ_k(ρ)`,
`ρ_k = ℰ_k(ρ)/p_k` — each for every `q ∈ [0, 1]`; (vi) faithfulness: if `G` is connected then for
every `q ∈ (0, 1)`, `Q^q_ρ = 0` iff `ρ` is G-symmetric. Distributions and instruments have
countably many outcomes. -/
theorem proposition_A_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    -- (i) positivity
    (∀ {d : Type} [Fintype d] [DecidableEq d] (U : G → Matrix d d ℂ), IsProjUnitaryRep U →
      MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j) →
      ∀ ρ : Matrix d d ℂ, IsState ρ → ∀ q ∈ Set.Icc (0 : ℝ) 1, (QGTU 𝓘(ℝ, E) U ρ b q).PosSemidef) ∧
    -- (ii) additivity
    (∀ {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
      (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ), IsProjUnitaryRep U → IsProjUnitaryRep U' →
      MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j) →
      MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d' → d' → ℂ) (fun g (i j : d') => U' g i j) →
      ∀ (ρ : Matrix d d ℂ) (σ : Matrix d' d' ℂ), IsState ρ → IsState σ →
      ∀ q ∈ Set.Icc (0 : ℝ) 1,
        QGTU 𝓘(ℝ, E) (fun g => Matrix.kroneckerMap (· * ·) (U g) (U' g))
            (Matrix.kroneckerMap (· * ·) ρ σ) b q =
          QGTU 𝓘(ℝ, E) U ρ b q + QGTU 𝓘(ℝ, E) U' σ b q) ∧
    -- (iii) convexity
    (∀ {d : Type} [Fintype d] [DecidableEq d] (U : G → Matrix d d ℂ), IsProjUnitaryRep U →
      MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j) →
      ∀ {K : Type} [Countable K] (p : K → ℝ) (ρk : K → Matrix d d ℂ),
        (∀ k, 0 ≤ p k) → HasSum p 1 → (∀ k, IsState (ρk k)) →
        ∀ q ∈ Set.Icc (0 : ℝ) 1,
          ((∑' k, (p k : ℂ) • QGTU 𝓘(ℝ, E) U (ρk k) b q) -
            QGTU 𝓘(ℝ, E) U (∑' k, (p k : ℂ) • ρk k) b q).PosSemidef) ∧
    -- (iv) monotonicity
    (∀ {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
      (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ), IsProjUnitaryRep U → IsProjUnitaryRep U' →
      MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j) →
      MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d' → d' → ℂ) (fun g (i j : d') => U' g i j) →
      ∀ ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ, WildeQIT.EntBreaking.IsQuantumChannel ℰ →
        IsCovariant U U' ℰ → ∀ ρ : Matrix d d ℂ, IsState ρ → ∀ q ∈ Set.Icc (0 : ℝ) 1,
        (QGTU 𝓘(ℝ, E) U ρ b q - QGTU 𝓘(ℝ, E) U' (ℰ ρ) b q).PosSemidef) ∧
    -- (v) strong monotonicity
    (∀ {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
      (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ), IsProjUnitaryRep U → IsProjUnitaryRep U' →
      MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j) →
      MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d' → d' → ℂ) (fun g (i j : d') => U' g i j) →
      ∀ {K : Type} [Countable K] (ℰ : K → Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ),
        (∀ k, QAlgorithms.Entanglement.IsCompletelyPositive (ℰ k)) →
        (∀ k, IsCovariant U U' (ℰ k)) →
        (∀ k (X : Matrix d d ℂ), X.PosSemidef → ((ℰ k) X).trace.re ≤ X.trace.re) →
        (∀ X : Matrix d d ℂ, HasSum (fun k => ((ℰ k) X).trace) X.trace) →
        ∀ ρ : Matrix d d ℂ, IsState ρ → ∀ q ∈ Set.Icc (0 : ℝ) 1,
          (QGTU 𝓘(ℝ, E) U ρ b q - ∑' k, (if 0 < ((ℰ k) ρ).trace.re then
            (((ℰ k) ρ).trace) • QGTU 𝓘(ℝ, E) U' ((((ℰ k) ρ).trace)⁻¹ • (ℰ k) ρ) b q
            else 0)).PosSemidef) ∧
    -- (vi) faithfulness
    (ConnectedSpace G → ∀ {d : Type} [Fintype d] [DecidableEq d] (U : G → Matrix d d ℂ),
      IsProjUnitaryRep U →
      MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j) →
      ∀ ρ : Matrix d d ℂ, IsState ρ → ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        (QGTU 𝓘(ℝ, E) U ρ b q = 0 ↔ ∀ g, conjAct U g ρ = ρ)) := by sorry

end SymBreakQGT
