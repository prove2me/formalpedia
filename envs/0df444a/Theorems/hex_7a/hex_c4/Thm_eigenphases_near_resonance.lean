-- Prove2me | Theorems.hex_7a.hex_c4.Thm_eigenphases_near_resonance
-- name    : eigenphases_near_resonance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:40:51.993896+00:00
-- url     : https://prove2.me/theorems/7ac413a1-681b-5890-9f3a-f9fcec403945
-- title:
--   eigenphases near resonance: eigenphases near resonance
-- statement:
--   Suppose `k² = λ_j(F(r_*𝔻))` for every index `j` in a finite set
--   `J` of indices `≥ 1` (so `#J` is at most the multiplicity of `k²`). For every `π < α < 2π`
--   and every nonresonant radius `r < r_*` sufficiently close to `r_*`, the unitary `U_{r,k}` has
--   `#J` orthonormal eigenvectors with eigenvalues `e^{iθ}`, `θ ∈ (α, 2π)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2852-L2906
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2852-L2906

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem eigenphases_near_resonance (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (F '' ball 0 rs) j = ENNReal.ofReal (k ^ 2))
    {α : ℝ} (hα : α ∈ Ioo π (2 * π)) :
    ∀ᶠ r in 𝓝[<] rs,
      (∀ j : ℕ, 1 ≤ j → dirichletEigenvalue (F '' ball 0 r) j ≠ ENNReal.ofReal (k ^ 2)) →
      ∃ (u : Fin J.card → L2N) (θ : Fin J.card → ℝ), Orthonormal ℂ u ∧
        (∀ i, θ i ∈ Ioo α (2 * π)) ∧ ∀ i, holU F k r (u i) = exp (θ i * I) • u i := by sorry
