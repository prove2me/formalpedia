-- Prove2me | Theorems.hex_6a.hex_e9.Thm_exists_holomorphic_inverse
-- name    : exists_holomorphic_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:31:09.414297+00:00
-- url     : https://prove2.me/theorems/6ae97adf-9dfd-5290-bdbd-6c4b5cffb6eb
-- title:
--   exists holomorphic inverse: exists holomorphic inverse
-- statement:
--   An injective holomorphic map on a connected open set has a holomorphic inverse on its
--   (open) image.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7556-L7585
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7556-L7585

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex

theorem exists_holomorphic_inverse {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hinj : InjOn f D) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (f '' D) ∧ MapsTo g (f '' D) D ∧
      (∀ z ∈ D, g (f z) = z) ∧ ∀ w ∈ f '' D, f (g w) = w := by sorry
