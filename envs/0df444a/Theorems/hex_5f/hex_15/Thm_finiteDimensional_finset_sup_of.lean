-- Prove2me | Theorems.hex_5f.hex_15.Thm_finiteDimensional_finset_sup_of
-- name    : finiteDimensional_finset_sup_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:51.373031+00:00
-- url     : https://prove2.me/theorems/5f155bdc-ab07-5853-9655-9a3a54fbae5c
-- title:
--   finite Dimensional finset sup of: finite Dimensional finset sup of
-- statement:
--   The finite Dimensional finset sup of construction uses the finite Dimensional finset sup of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6213-L6223
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6213-L6223

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem finiteDimensional_finset_sup_of {ι' : Type*} (s : Finset ι') (K : ι' → Submodule ℂ E)
    (hK : ∀ t ∈ s, FiniteDimensional ℂ (K t)) :
    FiniteDimensional ℂ ↥(s.sup K : Submodule ℂ E) := by sorry
