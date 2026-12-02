-- Prove2me | Theorems.hex_4a.hex_98.Thm_MarshallHall_GeneralGrushko_nielsenMinimal_no_strict_mulRight_inv_descent
-- name    : MarshallHall.GeneralGrushko.nielsenMinimal_no_strict_mulRight_inv_descent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:09:20.436152+00:00
-- url     : https://prove2.me/theorems/4a98931e-0e67-541d-a85c-cff119978cde
-- title:
--   General Grushko: nielsen Minimal no strict mul Right inv descent
-- statement:
--   The General Grushko construction uses the nielsen Minimal no strict mul Right inv descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L1092-L1099
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L1092-L1099

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.nielsenMinimal_no_strict_mulRight_inv_descent {n : ℕ}
    {x : Fin n → G ∗ H} (hmin : NielsenMinimal x)
    (i j : Fin n) (hij : i ≠ j) :
    ¬ factorWordLength (x i * (x j)⁻¹) < factorWordLength (x i) := by sorry
