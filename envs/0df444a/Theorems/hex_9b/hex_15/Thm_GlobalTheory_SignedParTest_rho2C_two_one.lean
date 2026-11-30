-- Prove2me | Theorems.hex_9b.hex_15.Thm_GlobalTheory_SignedParTest_rho2C_two_one
-- name    : GlobalTheory.SignedParTest.rho2C_two_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:01:44.245383+00:00
-- url     : https://prove2.me/theorems/9b15d2ec-c2d0-5ca6-9263-c4364d55c57b
-- title:
--   Signed Par Test: rho2 C two one
-- statement:
--   The Signed Par Test construction uses the rho2 C two one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BlattnerShiftsSignedParameters.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BlattnerShiftsSignedParameters.lean#L78-L82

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

theorem GlobalTheory.SignedParTest.rho2C_two_one : rhoOfIndex (p := 2) (q := 1) (.inl 0) = 1 ∧ rhoOfIndex (p := 2) (q := 1) (.inl 1) = -1 ∧
    rhoOfIndex (p := 2) (q := 1) (.inr 0) = 0 := by sorry
