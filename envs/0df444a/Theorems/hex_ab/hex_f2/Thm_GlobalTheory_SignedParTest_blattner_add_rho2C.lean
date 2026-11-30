-- Prove2me | Theorems.hex_ab.hex_f2.Thm_GlobalTheory_SignedParTest_blattner_add_rho2C
-- name    : GlobalTheory.SignedParTest.blattner_add_rho2C
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:11:48.141402+00:00
-- url     : https://prove2.me/theorems/abf23b5b-e51a-5f3a-98e8-938fe846e0f6
-- title:
--   Signed Par Test: blattner add rho2 C
-- statement:
--   The Signed Par Test construction uses the blattner add rho2 C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BlattnerShiftsSignedParameters.lean#L84-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BlattnerShiftsSignedParameters.lean#L84-L110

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

theorem GlobalTheory.SignedParTest.blattner_add_rho2C {p q : ℕ} {lam : Ix p q → ℚ} (h : IsParam lam) (a : Ix p q) :
    blattner lam a + rhoOfIndex a = lam a +
      (((Finset.univ.filter fun b => lam b < lam a).card : ℚ) -
        ((Finset.univ.filter fun b => lam a < lam b).card : ℚ)) / 2 := by sorry
