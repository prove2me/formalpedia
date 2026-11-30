-- Prove2me | Theorems.hex_5d.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_eval_smul_of_homog_6159d28d2047
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_eval_smul_of_homog_6159d28d2047
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:18.66147+00:00
-- url     : https://prove2.me/theorems/5dd465f6-6dd3-5f69-ad86-fe8ffc734582
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure eval smul of homog 6159d28d2047: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure eval smul of homog 6159d2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure eval smul of homog 6159d28d2047 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure eval smul of homog 6159d28d2047 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiSymMeasure.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiSymMeasure.lean#L16-L26

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSymMeasure
variable {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_eval_smul_of_homog_6159d28d2047 {J R : Type*} [Fintype J] [CommRing R] {φ : MvPolynomial J R} {d : ℕ}
    (hφ : φ.IsHomogeneous d) (c : R) (z : J → R) : eval (c • z) φ = c ^ d * eval z φ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiSymMeasure».«eval_smul_of_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_eval_smul_of_homog_6159d28d2047
