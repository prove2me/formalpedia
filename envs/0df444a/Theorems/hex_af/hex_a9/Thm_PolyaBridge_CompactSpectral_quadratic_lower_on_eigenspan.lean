-- Prove2me | Theorems.hex_af.hex_a9.Thm_PolyaBridge_CompactSpectral_quadratic_lower_on_eigenspan
-- name    : PolyaBridge.CompactSpectral.quadratic_lower_on_eigenspan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:59:23.979353+00:00
-- url     : https://prove2.me/theorems/afa943f3-eb06-426b-bfd6-d49ed78d5b21
-- title:
--   Compact Spectral: quadratic lower on eigenspan
-- statement:
--   On the span of orthonormal eigenvectors with eigenvalues at least `s`, the
--   quadratic form is at least `s` times the norm squared.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4639-L4648
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4639-L4648

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.CompactSpectral.quadratic_lower_on_eigenspan {T : H →L[ℝ] H} {n : ℕ}
    {g : Fin n → H} (hg : Orthonormal ℝ g) (ν : Fin n → ℝ)
    (hEigen : ∀ i, T (g i) = ν i • g i) {s : ℝ} (hs : ∀ i, s ≤ ν i)
    {x : H} (hx : x ∈ Submodule.span ℝ (Set.range g)) :
    s * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ := by sorry
