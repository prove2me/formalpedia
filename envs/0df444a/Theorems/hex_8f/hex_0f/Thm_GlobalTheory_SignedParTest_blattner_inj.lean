-- Prove2me | Theorems.hex_8f.hex_0f.Thm_GlobalTheory_SignedParTest_blattner_inj
-- name    : GlobalTheory.SignedParTest.blattner_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:58:56.162182+00:00
-- url     : https://prove2.me/theorems/8f0f8446-09e4-5f67-88b4-0c15d9f0592b
-- title:
--   Signed Par Test: blattner inj
-- statement:
--   The Signed Par Test construction uses the blattner inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BlattnerShiftsSignedParameters.lean#L112-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BlattnerShiftsSignedParameters.lean#L112-L140

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Matrix
open GlobalTheory GlobalTheory.SignedParTest

theorem GlobalTheory.SignedParTest.blattner_inj {p q : ℕ} {l l' : Ix p q → ℚ} (h : IsParam l) (h' : IsParam l') (e : blattner l = blattner l') :
    l = l' := by sorry
