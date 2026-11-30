-- Prove2me | Theorems.hex_91.hex_a0.Thm_Auto_card_le_of_mem_Eband
-- name    : Auto.card_le_of_mem_Eband
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:37:24.689133+00:00
-- url     : https://prove2.me/theorems/91a09e7b-f42c-5533-8028-2e1fe431079d
-- title:
--   Auto: card le of mem Eband
-- statement:
--   **(3.11)**: at most four bands contain any given point.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L396-L409
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L396-L409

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

theorem Auto.card_le_of_mem_Eband {D : ℝ} (hD : 0 < D) (ξ : EuclideanSpace ℝ (Fin 3))
    (S : Finset ℕ) (hS : ∀ s ∈ S, ξ ∈ Eband D s) : S.card ≤ 4 := by sorry
