-- Prove2me | Theorems.hex_a4.hex_29.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_exists_isCovolOne_2d51f7dede53
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_exists_isCovolOne_2d51f7dede53
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:08:39.592632+00:00
-- url     : https://prove2.me/theorems/a42978b6-1233-547b-b87e-8685824f8134
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V exists is Covol One 2d51f7dede53: P2 M Global Theory Companion Theory Hypotheses  One V exists is Covol One 2d51f7dede53
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V exists is Covol One 2d51f7dede53 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V exists is Covol One 2d51f7dede53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsAdelicHaarCovolumeOne.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsAdelicHaarCovolumeOne.lean#L9-L17

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_7b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAdelicHaarCovolumeOne
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_exists_isCovolOne_2d51f7dede53 : ∀ (F : Type) [Field F] [NumberField F], ∃ db : Measure (AF F), IsCovolOne db := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«exists_isCovolOne» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_exists_isCovolOne_2d51f7dede53
