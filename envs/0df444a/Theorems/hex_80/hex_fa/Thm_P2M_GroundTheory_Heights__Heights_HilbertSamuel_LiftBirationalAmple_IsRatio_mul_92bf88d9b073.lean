-- Prove2me | Theorems.hex_80.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_mul_92bf88d9b073
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_mul_92bf88d9b073
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:01:35.003835+00:00
-- url     : https://prove2.me/theorems/80fade3f-943f-4126-a5fe-0e8f1c0ac5bb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample Is Ratio mul 92bf88d9b073: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample Is Ratio mul 92bf88d9b073
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample Is Ratio mul 92bf88d9b073 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample Is Ratio mul 92bf88d9b073 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L130-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L130-L136

import Mathlib
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Theorems.hex_ca.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mul_e9cf23a6149a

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_mul_92bf88d9b073 {w w' : Ω} (hw : IsRatio z w) (hw' : IsRatio z w') : IsRatio z (w * w') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalAmple».«IsRatio».«mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_mul_92bf88d9b073
