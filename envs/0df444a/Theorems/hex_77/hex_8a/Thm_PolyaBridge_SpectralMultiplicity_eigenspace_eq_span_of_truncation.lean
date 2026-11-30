-- Prove2me | Theorems.hex_77.hex_8a.Thm_PolyaBridge_SpectralMultiplicity_eigenspace_eq_span_of_truncation
-- name    : PolyaBridge.SpectralMultiplicity.eigenspace_eq_span_of_truncation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:23.131015+00:00
-- url     : https://prove2.me/theorems/778a3e83-6ebe-504d-9ced-60837a33b7ff
-- title:
--   Spectral Multiplicity: eigenspace eq span of truncation
-- statement:
--   Once a finite truncation reaches below `μ`, its vectors with eigenvalue `μ`
--   span the entire `μ`-eigenspace.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7935-L7985
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7935-L7985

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

theorem PolyaBridge.SpectralMultiplicity.eigenspace_eq_span_of_truncation {T : H →L[ℝ] H}
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {n : ℕ} (hn : 0 < n) (f : CompactSpectral.PositiveEigenFamily T n)
    {μ : ℝ} (hBelow : f.values (n - 1) < μ) :
    Module.End.eigenspace T.toLinearMap μ = Submodule.span ℝ
      (Set.range (fun i : {i : Fin n // f.values i = μ} => f.vectors i.val)) := by sorry
