-- Prove2me | Theorems.hex_b1.hex_1e.Thm_PolyaBridge_SpectralMinmax_minmax_eq_reciprocal_of_eigenfamily
-- name    : PolyaBridge.SpectralMinmax.minmax_eq_reciprocal_of_eigenfamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:15.763621+00:00
-- url     : https://prove2.me/theorems/b11e5890-5a5f-5d08-b331-37d4f7e2bbdb
-- title:
--   Spectral Minmax: minmax eq reciprocal of eigenfamily
-- statement:
--   The Spectral Minmax construction uses the minmax eq reciprocal of eigenfamily property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6146-L6153
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6146-L6153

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

theorem PolyaBridge.SpectralMinmax.minmax_eq_reciprocal_of_eigenfamily (J : V →L[ℝ] H)
    (hJ : Function.Injective J) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (hSym : ∀ u v, B u v = B v u)
    {j : ℕ} (hj : 0 < j)
    (f : CompactSpectral.PositiveEigenFamily (CoerciveForm.formInverse J B hB) j) :
    CoreMinmax.formMinmaxOn B J ⊤ j = ENNReal.ofReal (1 / f.values (j - 1)) := by sorry
