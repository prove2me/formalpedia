-- Prove2me | Theorems.hex_54.hex_e9.Thm_SymBreakQGT_proposition_E_3
-- name    : SymBreakQGT.proposition_E_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:04:03.600152+00:00
-- url     : https://prove2.me/theorems/54e92aae-64f9-5042-852b-ed20532fc471
-- title:
--   Proposition E.3 — SDP formula R(ρ→ρ′) = r_SDP with M(r, L) = [[rB′, LB], [BLᵀ, B]] ≥ 0, LK = rK′
-- statement:
--   **Proposition E.3** (semidefinite programming; arXiv:2609.11926v3, SM p. 27). Let `U`, `U'` be
--   continuous nonprojective unitary representations of a compact Lie group `G` on `ℂ^d`, `ℂ^{d'}`,
--   `p = dim G`, `X_i = −i ∂_{θ_i} U(g(θ))|_{θ=0}`, `X'_i` likewise in the same local coordinates
--   (a basis `b` of `T_eG`), and `ρ`, `ρ'` states with `Sym_G(ρ) ⊆ Sym_G(ρ')`. Then
--   `R(ρ → ρ') = r_SDP` (E.31), the supremum of `r` over `r ≥ 0`, `L ∈ ℝ^{2m_ρ' × 2m_ρ}`,
--   `LK = rK'`, `M(r, L) = [[rB', LB], [BLᵀ, B]] ≥ 0` (E.32)-(E.35), with `J_ρ`, `m_ρ`, `C`, `K`, `σ`, `Ω`,
--   `B` of (E.27)-(E.30) built from any eigenvalue decompositions of `ρ` and `ρ'`.
--
--   Differences from the source:
--   - encoding: compact Lie group G → Group G with a smooth charted structure modelled on a finite-dimensional ℝ-space E (LieGroup 𝓘(ℝ, E) ∞ G) and CompactSpace G; reason: Mathlib's Lie groups; same class
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: R(ρ→ρ′) and sup{r ≥ 0 : …} with values in [0, ∞] → ℝ≥0∞-valued convRate / supRatio (sSup of an empty set is 0, of an unbounded set ⊤); reason: the rate can be +∞; same values
--   - encoding: the eigenvalue decomposition ρ = Σ μ_k|k⟩⟨k| (non-unique for degenerate spectra) → every eigen-decomposition (μ, e) with IsEigenDecomp; reason: the paper's choice is arbitrary; the statement holds for each
--   - reading: X_i = −i∂_{θ_i}U(g(θ))|₀ in local coordinates g(θ) → generator: −i·mfderiv of U at e along a basis b of T_eG; reason: the coordinate vectors ∂_{θ_i}g(0) form a basis of T_eG; continuous representations are smooth
--   - encoding: m_ρ = max{1, |J_ρ|} modes, dummy mode when J_ρ = ∅ → SDPMode μ (pairs of J_ρ, or one dummy label); reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Proposition E.3, SM p. 27 (PDF 37)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Proposition E.3** (semidefinite programming; arXiv:2609.11926v3, SM p. 27). Let `U`, `U'` be
continuous nonprojective unitary representations of a compact Lie group `G` on `ℂ^d`, `ℂ^{d'}`,
`p = dim G`, `X_i = −i ∂_{θ_i} U(g(θ))|_{θ=0}`, `X'_i` likewise in the same local coordinates
(a basis `b` of `T_eG`), and `ρ`, `ρ'` states with `Sym_G(ρ) ⊆ Sym_G(ρ')`. Then
`R(ρ → ρ') = r_SDP` (E.31), the supremum of `r` over `r ≥ 0`, `L ∈ ℝ^{2m_ρ' × 2m_ρ}`,
`LK = rK'`, `M(r, L) = [[rB', LB], [BLᵀ, B]] ≥ 0` (E.32)-(E.35), with `J_ρ`, `m_ρ`, `C`, `K`, `σ`, `Ω`,
`B` of (E.27)-(E.30) built from any eigenvalue decompositions of `ρ` and `ρ'`. -/
theorem proposition_E_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G]
    {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ)
    (hU : IsUnitaryRep U) (hU' : IsUnitaryRep U') (hUc : Continuous U) (hU'c : Continuous U')
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (ρ : Matrix d d ℂ) (ρ' : Matrix d' d' ℂ) (hρ : IsState ρ) (hρ' : IsState ρ')
    (hsym : Sym U ρ ⊆ Sym U' ρ')
    (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ μ e)
    (μ' : d' → ℝ) (e' : OrthonormalBasis d' ℂ (EuclideanSpace ℂ d')) (he' : IsEigenDecomp ρ' μ' e') :
    convRate U U' ρ ρ' =
      rSDP (realK (sdpC μ e (fun i => generator 𝓘(ℝ, E) U (b i))))
        (realK (sdpC μ' e' (fun i => generator 𝓘(ℝ, E) U' (b i)))) (sdpB μ) (sdpB μ') := by sorry

end SymBreakQGT
