-- Prove2me | Theorems.hex_79.hex_03.Thm_OAI_SevenEighths_ResidueCharacter_inflate_global_units
-- name    : OAI.SevenEighths.ResidueCharacter.inflate_global_units
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:43:51.345207+00:00
-- url     : https://prove2.me/theorems/79035c3d-1052-41e2-a4c5-f04904e43a57
-- title:
--   Residue Character: inflate global units
-- statement:
--   The Residue Character construction uses the inflate global units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/ResidueCharacter.lean#L67-L72
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/ResidueCharacter.lean#L67-L72

import Definitions.hex_27.hex_69.Def_OAI_NumberTheory_DirichletL_ConductorPresentation
import Definitions.hex_23.hex_3a.Def_OAI_NumberTheory_DirichletL_ResidueCharacter
set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.ResidueCharacter
open SevenEighths.FiniteFourier SevenEighths.FiniteConductor
open SevenEighths.ConductorPresentation
open scoped Classical
noncomputable section
variable {A : Type*} [CommRing A]

theorem OAI.SevenEighths.ResidueCharacter.inflate_global_units {M L : Ideal A} (hML : M ≤ L) (χ : MulChar (A ⧸ L) ℂ)
    (hχ : ∀ u : Aˣ, χ (Ideal.Quotient.mk L u) = 1) :
    ∀ u : Aˣ, inflate hML χ (Ideal.Quotient.mk M u) = 1 := by sorry
