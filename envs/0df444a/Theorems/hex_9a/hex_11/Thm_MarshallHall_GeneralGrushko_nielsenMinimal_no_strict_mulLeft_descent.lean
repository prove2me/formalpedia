-- Prove2me | Theorems.hex_9a.hex_11.Thm_MarshallHall_GeneralGrushko_nielsenMinimal_no_strict_mulLeft_descent
-- name    : MarshallHall.GeneralGrushko.nielsenMinimal_no_strict_mulLeft_descent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:09:39.102762+00:00
-- url     : https://prove2.me/theorems/9a111669-0035-59d1-b13a-d200ee25501b
-- title:
--   General Grushko: nielsen Minimal no strict mul Left descent
-- statement:
--   The General Grushko construction uses the nielsen Minimal no strict mul Left descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L1101-L1108
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L1101-L1108

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.nielsenMinimal_no_strict_mulLeft_descent {n : ℕ}
    {x : Fin n → G ∗ H} (hmin : NielsenMinimal x)
    (i j : Fin n) (hij : i ≠ j) :
    ¬ factorWordLength (x j * x i) < factorWordLength (x i) := by sorry
