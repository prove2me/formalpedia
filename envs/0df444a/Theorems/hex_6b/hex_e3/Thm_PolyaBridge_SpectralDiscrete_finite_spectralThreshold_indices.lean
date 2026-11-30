-- Prove2me | Theorems.hex_6b.hex_e3.Thm_PolyaBridge_SpectralDiscrete_finite_spectralThreshold_indices
-- name    : PolyaBridge.SpectralDiscrete.finite_spectralThreshold_indices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:10.657818+00:00
-- url     : https://prove2.me/theorems/6be35fd9-963a-5d8d-83cd-0eb8bf073104
-- title:
--   Spectral Discrete: finite spectral Threshold indices
-- statement:
--   The Spectral Discrete construction uses the finite spectral Threshold indices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6661-L6665
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6661-L6665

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

theorem PolyaBridge.SpectralDiscrete.finite_spectralThreshold_indices {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T) {s : ℝ} (hs : 0 < s) :
    Set.Finite {j : ℕ | s ∈ CompactSpectral.SpectralThreshold T j} := by sorry
