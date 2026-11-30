-- Prove2me | Theorems.hex_6c.hex_cc.Thm_GlobalTheory_SignedParTest_lamSH_int
-- name    : GlobalTheory.SignedParTest.lamSH_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:01:46.683504+00:00
-- url     : https://prove2.me/theorems/6ccceac6-34ba-57be-a15e-dac1de5ffb7b
-- title:
--   Signed Par Test: lam SH int
-- statement:
--   The Signed Par Test construction uses the lam SH int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BlattnerShiftsSignedParameters.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BlattnerShiftsSignedParameters.lean#L52-L63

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

theorem GlobalTheory.SignedParTest.lamSH_int (R : Ranks) (P : HCParam R) (a : Fin (2 * R.rS + R.k + 1)) :
    ∃ m : ℤ, lamSH R P a - (((2 * R.rS + R.k + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ) := by sorry
