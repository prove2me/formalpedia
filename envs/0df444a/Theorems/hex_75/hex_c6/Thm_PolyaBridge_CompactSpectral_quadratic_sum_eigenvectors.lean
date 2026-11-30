-- Prove2me | Theorems.hex_75.hex_c6.Thm_PolyaBridge_CompactSpectral_quadratic_sum_eigenvectors
-- name    : PolyaBridge.CompactSpectral.quadratic_sum_eigenvectors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:59:13.582355+00:00
-- url     : https://prove2.me/theorems/75c6d672-2edf-57ae-b58d-54b04e64fcf3
-- title:
--   Compact Spectral: quadratic sum eigenvectors
-- statement:
--   The Compact Spectral construction uses the quadratic sum eigenvectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4625-L4635
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4625-L4635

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

theorem PolyaBridge.CompactSpectral.quadratic_sum_eigenvectors {T : H →L[ℝ] H} {n : ℕ}
    {g : Fin n → H} (hg : Orthonormal ℝ g) (ν : Fin n → ℝ)
    (hEigen : ∀ i, T (g i) = ν i • g i) (c : Fin n → ℝ) :
    ⟪T (∑ i, c i • g i), ∑ i, c i • g i⟫_ℝ = ∑ i, ν i * c i ^ 2 := by sorry
