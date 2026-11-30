-- Prove2me | Theorems.hex_96.hex_be.Thm_kyFan_compress_gen_le
-- name    : kyFan_compress_gen_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:30:25.915631+00:00
-- url     : https://prove2.me/theorems/96be6e31-9eca-55cc-8296-a911404bf34d
-- title:
--   ky Fan compress gen le: ky Fan compress gen le
-- statement:
--   Ky Fan partial traces do not increase under compression by an isometry.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6161-L6173
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6161-L6173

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

theorem kyFan_compress_gen_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (hπι : ∀ x, π (ι x) = x) (m : ℕ) (A : E →L[ℂ] E) :
    kyFan m (π ∘L A ∘L ι) ≤ kyFan m A := by sorry
