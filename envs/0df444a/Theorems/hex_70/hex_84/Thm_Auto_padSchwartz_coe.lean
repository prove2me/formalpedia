-- Prove2me | Theorems.hex_70.hex_84.Thm_Auto_padSchwartz_coe
-- name    : Auto.padSchwartz_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:56:43.08841+00:00
-- url     : https://prove2.me/theorems/70840046-d636-50b5-9a07-0e000bff1cd2
-- title:
--   Auto: pad Schwartz coe
-- statement:
--   The Auto construction uses the pad Schwartz coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2012-L2014
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2012-L2014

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

theorem Auto.padSchwartz_coe {N : ℕ} (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (j : Fin N) :
    padSchwartz f (j : ℕ) = f j := by sorry
