-- Prove2me | Theorems.hex_60.hex_1d.Thm_PolyaBridge_SpectralMultiplicity_inner_eq_zero_of_distinct_eigenvalues
-- name    : PolyaBridge.SpectralMultiplicity.inner_eq_zero_of_distinct_eigenvalues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:38.941588+00:00
-- url     : https://prove2.me/theorems/601dfd73-dfee-4170-ba1c-93bbfdcf83f8
-- title:
--   Spectral Multiplicity: inner eq zero of distinct eigenvalues
-- statement:
--   The Spectral Multiplicity construction uses the inner eq zero of distinct eigenvalues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7923-L7931
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7923-L7931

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

theorem PolyaBridge.SpectralMultiplicity.inner_eq_zero_of_distinct_eigenvalues {T : H →L[ℝ] H}
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {μ ν : ℝ} {x y : H} (hTx : T x = μ • x) (hTy : T y = ν • y)
    (hne : μ ≠ ν) : ⟪x, y⟫_ℝ = 0 := by sorry
