-- Prove2me | Theorems.hex_6a.hex_3c.Thm_exists_helmholtz_potential
-- name    : exists_helmholtz_potential
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:37.210527+00:00
-- url     : https://prove2.me/theorems/6a3cc5c0-c1e4-51a4-8abe-946ae3e5b10f
-- title:
--   exists helmholtz potential: exists helmholtz potential
-- statement:
--   Fourier construction of a potential.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4097-L4179
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4097-L4179

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem exists_helmholtz_potential {k : ℝ} (hk : 0 < k) {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (hvan : ∀ ξ : ℂ, ‖ξ‖ = k / (2 * π) → 𝓕 G ξ = 0) :
    ∃ w : ℂ → ℂ, ContDiff ℝ 2 w ∧
      (∀ z, Laplacian.laplacian w z + (k : ℂ) ^ 2 * w z = -G z) ∧
      MemLp w 2 ∧ MemLp (fderiv ℝ w) 2 := by sorry
