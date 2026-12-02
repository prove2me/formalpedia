-- Prove2me | Theorems.hex_c4.hex_60.Thm_MarshallHall_GeneralGrushko_binaryReducedWord_inl_mul_of_fstIdx_ne
-- name    : MarshallHall.GeneralGrushko.binaryReducedWord_inl_mul_of_fstIdx_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:07:59.245643+00:00
-- url     : https://prove2.me/theorems/c46020c9-7641-575b-a45e-d61c28ba204d
-- title:
--   General Grushko: binary Reduced Word inl mul of fst Idx ne
-- statement:
--   The General Grushko construction uses the binary Reduced Word inl mul of fst Idx ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L447-L464
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L447-L464

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryReducedWord_inl_mul_of_fstIdx_ne (g : G) (x : G ∗ H)
    (hidx : (binaryReducedWord (G := G) (H := H) x).fstIdx ≠ some false)
    (hg : g ≠ 1) :
    binaryReducedWord (G := G) (H := H) (inl g * x) =
      Monoid.CoprodI.Word.cons g (binaryReducedWord x) hidx hg := by sorry
