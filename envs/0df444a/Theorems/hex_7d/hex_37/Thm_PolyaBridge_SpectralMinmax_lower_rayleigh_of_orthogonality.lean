-- Prove2me | Theorems.hex_7d.hex_37.Thm_PolyaBridge_SpectralMinmax_lower_rayleigh_of_orthogonality
-- name    : PolyaBridge.SpectralMinmax.lower_rayleigh_of_orthogonality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:09.422245+00:00
-- url     : https://prove2.me/theorems/7d378423-0b96-5123-a241-d31615606f08
-- title:
--   Spectral Minmax: lower rayleigh of orthogonality
-- statement:
--   The Spectral Minmax construction uses the lower rayleigh of orthogonality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6021-L6057
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6021-L6057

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

theorem PolyaBridge.SpectralMinmax.lower_rayleigh_of_orthogonality (J : V →L[ℝ] H)
    (hJ : Function.Injective J) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (hSym : ∀ u v, B u v = B v u)
    {j : ℕ} (hj : 0 < j)
    (f : CompactSpectral.PositiveEigenFamily (CoerciveForm.formInverse J B hB) j)
    {u : V} (hu : u ≠ 0)
    (hOrth : ∀ l < j - 1, ⟪f.vectors l, J u⟫_ℝ = 0) :
    ENNReal.ofReal (1 / f.values (j - 1)) ≤ CoreMinmax.formRayleigh B J u := by sorry
