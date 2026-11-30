-- Prove2me | Theorems.hex_82.hex_58.Thm_P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_local_sheets_fa5eba75e999
-- name    : P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_local_sheets_fa5eba75e999
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:15:03.960141+00:00
-- url     : https://prove2.me/theorems/825811a1-9307-5cc4-aaa9-a9df126f0cec
-- title:
--   P2 M Ground Theory Heights  Heights Discriminant Sheet Cover local sheets fa5eba75e999: P2 M Ground Theory Heights  Heights Discriminant Sheet Cover local sheets fa5eba75e999
-- statement:
--   The P2 M Ground Theory Heights  Heights Discriminant Sheet Cover local sheets fa5eba75e999 construction uses the P2 M Ground Theory Heights  Heights Discriminant Sheet Cover local sheets fa5eba75e999 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PDiscriminantSheetCover.lean#L44-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PDiscriminantSheetCover.lean#L44-L92

import Mathlib
import Definitions.hex_a1.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDiscriminantSheetCover
import Definitions.hex_fd.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNullSmaller
import Definitions.hex_8c.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMassFinite
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.DiscriminantSheetCover

theorem P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_local_sheets_fa5eba75e999 {n d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {P : MvPolynomial (Fin d) ℂ} {N : ℕ}
    (hcov : ∀ y : Fin d → ℂ, eval y P ≠ 0 →
        (fibre J A y).Finite ∧ (fibre J A y).ncard = N ∧
        ∀ x ∈ fibre J A y, ∃ (U : Set (Fin d → ℂ)) (V : Set (Fin n → ℂ))
          (g : (Fin d → ℂ) → (Fin n → ℂ)), IsOpen U ∧ y ∈ U ∧ IsOpen V ∧ x ∈ V ∧
            DifferentiableOn ℂ g U ∧ g y = x ∧ (∀ w ∈ U, A.mulVec (g w) = w) ∧
            zeroSet J ∩ V = g '' U)
    (y₀ : Fin d → ℂ) (hy₀ : eval y₀ P ≠ 0) :
    ∃ W : Set (Fin d → ℂ), IsOpen W ∧ y₀ ∈ W ∧ W ⊆ {y | eval y P ≠ 0} ∧
      ∃ s : Fin N → (Fin d → ℂ) → Fin n → ℂ, (∀ j, DifferentiableOn ℂ (s j) W) ∧
        ∀ y ∈ W, fibre J A y = Set.range (fun j => s j y) ∧ Function.Injective (fun j => s j y) ∧
          ∀ j, IsSheetAt J A (s j y) (s j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DiscriminantSheetCover».«local_sheets» := P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_local_sheets_fa5eba75e999
