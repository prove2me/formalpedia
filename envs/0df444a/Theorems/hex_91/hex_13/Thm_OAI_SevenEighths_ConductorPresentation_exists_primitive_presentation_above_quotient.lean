-- Prove2me | Theorems.hex_91.hex_13.Thm_OAI_SevenEighths_ConductorPresentation_exists_primitive_presentation_above_quotient
-- name    : OAI.SevenEighths.ConductorPresentation.exists_primitive_presentation_above_quotient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:43:00.768513+00:00
-- url     : https://prove2.me/theorems/91131616-a747-4b92-865f-c457301f46ea
-- title:
--   Conductor Presentation: exists primitive presentation above quotient
-- statement:
--   The Conductor Presentation construction uses the exists primitive presentation above quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/ConductorPresentation.lean#L89-L103
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/ConductorPresentation.lean#L89-L103

import Definitions.hex_e9.hex_87.Def_OAI_NumberTheory_DirichletL_ConductorBounds
import Definitions.hex_68.hex_cd.Def_OAI_NumberTheory_DirichletL_CharacterTransport
import Definitions.hex_27.hex_69.Def_OAI_NumberTheory_DirichletL_ConductorPresentation
set_option autoImplicit false
open OAI
open OAI.SevenEighths
open OAI.SevenEighths.ConductorPresentation
open SevenEighths.FiniteFourier SevenEighths.FiniteConductor
open scoped Classical
noncomputable section
variable {A : Type*} [CommRing A] [hDedekind : IsDedekindDomain A] [hInfinite : Infinite A]
include hDedekind hInfinite

theorem OAI.SevenEighths.ConductorPresentation.exists_primitive_presentation_above_quotient
    (M : Ideal A) [Finite (A ⧸ M)] (χ : MulChar (A ⧸ M) ℂ)
    (J : Ideal (A ⧸ M)) (hJ : FactorsThroughIdeal χ J) :
    ∃ (K : Ideal A) (φ : MulChar (A ⧸ K) ℂ),
      M ≤ K ∧ J.comap (Ideal.Quotient.mk M) ≤ K ∧ K ≠ ⊥ ∧
      IsPrimitiveOnIdeals φ ∧ K.cardQuot ≤ (J.comap (Ideal.Quotient.mk M)).cardQuot ∧
      ∀ a : A, χ (Ideal.Quotient.mk M a) =
        if IsUnit (Ideal.Quotient.mk M a) then φ (Ideal.Quotient.mk K a) else 0 := by sorry
