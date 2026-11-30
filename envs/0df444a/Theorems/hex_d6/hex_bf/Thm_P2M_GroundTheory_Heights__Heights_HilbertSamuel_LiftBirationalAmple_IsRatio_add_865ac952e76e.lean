-- Prove2me | Theorems.hex_d6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_add_865ac952e76e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_add_865ac952e76e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:14:53.016242+00:00
-- url     : https://prove2.me/theorems/d6bfe633-84d4-58f2-b575-943fc7c7a68d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample Is Ratio add 865ac952e76e: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample Is Ratio add 865ac952e76e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample Is Ratio add 865ac952e76e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample Is Ratio add 865ac952e76e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L122-L128

import Mathlib
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalAmple
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] {J : Type} [Fintype J] (z : (Σ _ : Unit, J) → Ω)
variable {z}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_add_865ac952e76e {w w' : Ω} (hw : IsRatio z w) (hw' : IsRatio z w') : IsRatio z (w + w') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalAmple».«IsRatio».«add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_add_865ac952e76e
