-- Prove2me | Theorems.hex_59.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_posLog_le_of_sq_le_f10be1f4bc2e
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_posLog_le_of_sq_le_f10be1f4bc2e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:24.99948+00:00
-- url     : https://prove2.me/theorems/599c530d-025c-5369-b5b7-5d4f055924a1
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements pos Log le of sq le f10be1f4bc2e: P2 M Ground Theory Heights  Heights Nine Statements pos Log le of sq le f10be1f4bc2e
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements pos Log le of sq le f10be1f4bc2e construction uses the P2 M Ground Theory Heights  Heights Nine Statements pos Log le of sq le f10be1f4bc2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ULogBound.lean#L75-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ULogBound.lean#L75-L89

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_posLog_le_of_sq_le_f10be1f4bc2e {y C r : ℝ} (hC : 0 < C) (hr : 1 ≤ r) (h : y ^ 2 ≤ C * r) :
    Real.posLog y ≤ (|Real.log C| + Real.log r) / 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«posLog_le_of_sq_le» := P2M_GroundTheory_Heights__Heights_NineStatements_posLog_le_of_sq_le_f10be1f4bc2e
