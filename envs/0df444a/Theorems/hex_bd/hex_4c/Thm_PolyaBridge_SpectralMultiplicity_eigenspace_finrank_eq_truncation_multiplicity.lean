-- Prove2me | Theorems.hex_bd.hex_4c.Thm_PolyaBridge_SpectralMultiplicity_eigenspace_finrank_eq_truncation_multiplicity
-- name    : PolyaBridge.SpectralMultiplicity.eigenspace_finrank_eq_truncation_multiplicity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:27.368136+00:00
-- url     : https://prove2.me/theorems/bd4c2cd2-f12b-5353-9eac-623ba8cd4e06
-- title:
--   Spectral Multiplicity: eigenspace finrank eq truncation multiplicity
-- statement:
--   The Spectral Multiplicity construction uses the eigenspace finrank eq truncation multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7987-L7997
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7987-L7997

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
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open PolyaBridge PolyaBridge.SpectralMultiplicity
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.SpectralMultiplicity.eigenspace_finrank_eq_truncation_multiplicity {T : H →L[ℝ] H}
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {n : ℕ} (hn : 0 < n) (f : CompactSpectral.PositiveEigenFamily T n)
    {μ : ℝ} (hBelow : f.values (n - 1) < μ) :
    Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) =
      Nat.card {i : Fin n // f.values i = μ} := by sorry
