-- Prove2me | Theorems.hex_5b.hex_d7.Thm_OAI_SevenEighths_CenteredMomentCorrelation_fullCorrelation_product
-- name    : OAI.SevenEighths.CenteredMomentCorrelation.fullCorrelation_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:38:53.393326+00:00
-- url     : https://prove2.me/theorems/5bd76779-05f0-4faf-8707-4ae71ae934f5
-- title:
--   Centered Moment Correlation: full Correlation product
-- statement:
--   The Centered Moment Correlation construction uses the full Correlation product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Moments/CRT.lean#L25-L53
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Moments/CRT.lean#L25-L53

import Definitions.hex_82.hex_62.Def_OAI_NumberTheory_DirichletL_Moments_Correlation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Group.Pi.Units
import Definitions.hex_0d.hex_51.Def_OAI_NumberTheory_DirichletL_Moments_CRT
set_option autoImplicit false
open OAI
open scoped BigOperators Classical
open OAI.SevenEighths OAI.SevenEighths.CenteredMomentCorrelation
noncomputable section
variable {A B : Type*} [CommRing A] [CommRing B] [Fintype A] [Fintype B]

theorem OAI.SevenEighths.CenteredMomentCorrelation.fullCorrelation_product (u v k : A × B) (f₁ g₁ : A → ℂ) (f₂ g₂ : B → ℂ) :
    fullCorrelation (fun x => v * x) (fun y => u * y)
        (fun x => f₁ x.1 * f₂ x.2) (fun y => g₁ y.1 * g₂ y.2) k =
      fullCorrelation (fun x => v.1 * x) (fun y => u.1 * y) f₁ g₁ k.1 *
        fullCorrelation (fun x => v.2 * x) (fun y => u.2 * y) f₂ g₂ k.2 := by sorry
