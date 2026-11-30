-- Prove2me | Theorems.hex_be.hex_95.Thm_PolyaBridge_SpectralMinmax_exists_trial_vector_orthogonal
-- name    : PolyaBridge.SpectralMinmax.exists_trial_vector_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:03.348129+00:00
-- url     : https://prove2.me/theorems/be953964-28ac-5b1d-a36c-e123b4260aa7
-- title:
--   Spectral Minmax: exists trial vector orthogonal
-- statement:
--   The Spectral Minmax construction uses the exists trial vector orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5995-L6019
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5995-L6019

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
open PolyaBridge PolyaBridge.SpectralMinmax
open Set
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace V] [CompleteSpace H]

theorem PolyaBridge.SpectralMinmax.exists_trial_vector_orthogonal (J : V →L[ℝ] H)
    {j : ℕ} (hj : 0 < j) (W : Submodule ℝ V)
    (hWdim : Module.finrank ℝ W = j) (e : ℕ → H) :
    ∃ u : V, u ∈ W ∧ u ≠ 0 ∧ ∀ l < j - 1, ⟪e l, J u⟫_ℝ = 0 := by sorry
