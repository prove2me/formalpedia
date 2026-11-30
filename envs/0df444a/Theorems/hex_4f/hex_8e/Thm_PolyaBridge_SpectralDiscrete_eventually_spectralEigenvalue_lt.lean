-- Prove2me | Theorems.hex_4f.hex_8e.Thm_PolyaBridge_SpectralDiscrete_eventually_spectralEigenvalue_lt
-- name    : PolyaBridge.SpectralDiscrete.eventually_spectralEigenvalue_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:10.778877+00:00
-- url     : https://prove2.me/theorems/4f8e1d77-48dc-562f-9bea-f09879ce3195
-- title:
--   Spectral Discrete: eventually spectral Eigenvalue lt
-- statement:
--   Every fixed positive spectral threshold is eventually larger than the ordered eigenvalues.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6691-L6703
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6691-L6703

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralDiscrete
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H}
  (hCompact : IsCompactOperator T)
  (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
  (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
  (hInfinite : ¬ Module.Finite ℝ H)
include hCompact hSymmetric hPositive hInfinite

theorem PolyaBridge.SpectralDiscrete.eventually_spectralEigenvalue_lt {s : ℝ} (hs : 0 < s) :
    ∀ᶠ j : ℕ in atTop, CompactSpectral.spectralEigenvalue T j < s := by sorry
