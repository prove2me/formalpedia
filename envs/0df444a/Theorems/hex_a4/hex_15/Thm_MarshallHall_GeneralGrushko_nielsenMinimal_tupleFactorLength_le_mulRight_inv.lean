-- Prove2me | Theorems.hex_a4.hex_15.Thm_MarshallHall_GeneralGrushko_nielsenMinimal_tupleFactorLength_le_mulRight_inv
-- name    : MarshallHall.GeneralGrushko.nielsenMinimal_tupleFactorLength_le_mulRight_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:09:19.438151+00:00
-- url     : https://prove2.me/theorems/a415807a-e12f-525c-a046-ee803526739a
-- title:
--   General Grushko: nielsen Minimal tuple Factor Length le mul Right inv
-- statement:
--   The General Grushko construction uses the nielsen Minimal tuple Factor Length le mul Right inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L1077-L1083
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L1077-L1083

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.nielsenMinimal_tupleFactorLength_le_mulRight_inv {n : ℕ}
    {x : Fin n → G ∗ H} (hmin : NielsenMinimal x)
    (i j : Fin n) (hij : i ≠ j) :
    tupleFactorLength x ≤
      tupleFactorLength (Function.update x i (x i * (x j)⁻¹)) := by sorry
