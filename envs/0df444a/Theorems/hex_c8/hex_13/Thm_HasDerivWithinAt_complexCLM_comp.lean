-- Prove2me | Theorems.hex_c8.hex_13.Thm_HasDerivWithinAt_complexCLM_comp
-- name    : HasDerivWithinAt.complexCLM_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:00.939043+00:00
-- url     : https://prove2.me/theorems/c813dd07-168a-5bd0-8453-d6e8732a0242
-- title:
--   Has Deriv Within At: complex CLM comp
-- statement:
--   Composition of a real derivative with a complex-linear map.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3300-L3304
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3300-L3304

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem HasDerivWithinAt.complexCLM_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {V : ℝ → F} {V' : F} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt V V' s t) (Φ : F →L[ℂ] G) :
    HasDerivWithinAt (fun x => Φ (V x)) (Φ V') s t := by sorry
