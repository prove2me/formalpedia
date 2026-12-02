-- Prove2me | Theorems.hex_50.hex_ef.Thm_MarshallHall_GeneralGrushko_binaryReducedWord_factorWordProd_of_reduced
-- name    : MarshallHall.GeneralGrushko.binaryReducedWord_factorWordProd_of_reduced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:08:09.494159+00:00
-- url     : https://prove2.me/theorems/50ef64fd-4ffb-5832-aa43-9185835ae56b
-- title:
--   General Grushko: binary Reduced Word factor Word Prod of reduced
-- statement:
--   The General Grushko construction uses the binary Reduced Word factor Word Prod of reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L697-L758
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L697-L758

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl


set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryReducedWord_factorWordProd_of_reduced {u : List (Sum G H)}
    (hne : ∀ a ∈ u, a ≠ Sum.inl 1 ∧ a ≠ Sum.inr 1)
    (hchain : u.IsChain (fun a b =>
      binarySumIndex (G := G) (H := H) a ≠
        binarySumIndex (G := G) (H := H) b)) :
    binaryReducedWord (G := G) (H := H) (factorWordProd u) =
      { toList := u.map (sumToSigma (G := G) (H := H)),
        ne_one := by
          intro z hz
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
          cases a with
          | inl g =>
              change g ≠ (1 : G)
              intro hg
              apply (hne (Sum.inl g) ha).1
              exact congrArg (fun z : G => Sum.inl z) hg
          | inr h =>
              change h ≠ (1 : H)
              intro hh
              apply (hne (Sum.inr h) ha).2
              exact congrArg (fun z : H => Sum.inr z) hh,
        chain_ne := by
          rw [List.isChain_map]
          exact hchain.imp (by
            intro a b hab
            simpa only [sumToSigma_fst] using hab) } := by sorry
