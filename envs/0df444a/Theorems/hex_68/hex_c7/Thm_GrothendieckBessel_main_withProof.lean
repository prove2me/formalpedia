-- Prove2me | Theorems.hex_68.hex_c7.Thm_GrothendieckBessel_main_withProof
-- name    : GrothendieckBessel.main_withProof
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:51:12.786896+00:00
-- url     : https://prove2.me/theorems/68c7f388-ceaa-5c55-b69b-d177c52420de
-- title:
--   Grothendieck Bessel: main with Proof
-- statement:
--   The Grothendieck Bessel construction uses the main with Proof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Showcase_WithProofs.lean#L16-L25
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Showcase_WithProofs.lean#L16-L25

import Definitions.hex_69.hex_bc.Def_Lean_Code_Main
import Definitions.hex_fa.hex_7e.Def_Showcase_WithProofs
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
open GrothendieckBessel

theorem GrothendieckBessel.main_withProof
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : ℕ → H) (hx : BesselSequenceBoundOne x) :
    ∃ f : ℕ → ℝ → ℂ,
      (∀ j, AEStronglyMeasurable (f j) μ) ∧
      (∀ j t, t ∈ unitInterval → ‖f j t‖ ≤ 1) ∧
      ∀ j k,
        ⟪x k, x j⟫_ℂ =
          ∫ t in unitInterval, f j t * star (f k t) := by sorry
