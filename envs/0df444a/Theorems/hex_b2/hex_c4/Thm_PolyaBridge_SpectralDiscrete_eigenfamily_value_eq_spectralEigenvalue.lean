-- Prove2me | Theorems.hex_b2.hex_c4.Thm_PolyaBridge_SpectralDiscrete_eigenfamily_value_eq_spectralEigenvalue
-- name    : PolyaBridge.SpectralDiscrete.eigenfamily_value_eq_spectralEigenvalue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:09:51.120104+00:00
-- url     : https://prove2.me/theorems/b2c4ab02-25d4-4854-bf03-cd3bd0354a45
-- title:
--   Spectral Discrete: eigenfamily value eq spectral Eigenvalue
-- statement:
--   Every value in a finite successive-maximizer family agrees with the
--   independent threshold definition at its own index.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6669-L6680
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6669-L6680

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

theorem PolyaBridge.SpectralDiscrete.eigenfamily_value_eq_spectralEigenvalue {T : H →L[ℝ] H} {n : ℕ}
    (f : CompactSpectral.PositiveEigenFamily T n) {i : ℕ} (hi : i < n) :
    CompactSpectral.spectralEigenvalue T (i + 1) = f.values i := by sorry
