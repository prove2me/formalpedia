-- Prove2me | Theorems.hex_4a.hex_5a.Thm_Auto_padSchwartz_of_lt
-- name    : Auto.padSchwartz_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:52:15.680861+00:00
-- url     : https://prove2.me/theorems/4a5a7700-41d5-51f0-956d-6e0afcb6d09d
-- title:
--   Auto: pad Schwartz of lt
-- statement:
--   The Auto construction uses the pad Schwartz of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2009-L2010
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2009-L2010

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate

theorem Auto.padSchwartz_of_lt {N : ℕ} (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    {j : ℕ} (h : j < N) : padSchwartz f j = f ⟨j, h⟩ := by sorry
