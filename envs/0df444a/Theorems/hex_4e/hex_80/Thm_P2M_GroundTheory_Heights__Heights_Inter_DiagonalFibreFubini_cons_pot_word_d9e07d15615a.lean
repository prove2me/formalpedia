-- Prove2me | Theorems.hex_4e.hex_80.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_cons_pot_word_d9e07d15615a
-- name    : P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_cons_pot_word_d9e07d15615a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:40:32.500142+00:00
-- url     : https://prove2.me/theorems/4e800a73-3d1b-517c-9e26-8bc7012772fb
-- title:
--   P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini cons pot word d9e07d15615a: P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini cons pot word d9e07d15615a
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini cons pot word d9e07d15615a construction uses the P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini cons pot word d9e07d15615a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreFubini.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreFubini.lean#L21-L31

import Mathlib
import Definitions.hex_b1.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StWWFibrePoly
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.DiagonalFibreFubini
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_cons_pot_word_d9e07d15615a (D k i : ℕ) (hik : i < k) (X₀ X₁ A₀ : HermLine ι) :
    (Fin.cons (α := fun _ => ((Σ k, ι k) → ℂ) → ℝ) (fun z => Real.log (X₀.h z) - Real.log (X₁.h z))
        (pot (word D k i X₀ X₁ A₀)) : Fin (D + 1) → ((Σ k, ι k) → ℂ) → ℝ) =
      wwLinPot X₀ X₁ A₀ k (wordCoef i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«DiagonalFibreFubini».«cons_pot_word» := P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_cons_pot_word_d9e07d15615a
