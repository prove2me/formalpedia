-- Prove2me | Theorems.hex_52.hex_63.Thm_GlobalTheory_DefiniteCheck_jm_const
-- name    : GlobalTheory.DefiniteCheck.jm_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:18.500054+00:00
-- url     : https://prove2.me/theorems/5263a6bf-4465-5414-a61f-479ea64f6e66
-- title:
--   Definite Check: jm const
-- statement:
--   The Definite Check construction uses the jm const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsGoodFamily.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsGoodFamily.lean#L12-L15

import Mathlib
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_15.hex_af.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.S Matrix
open GlobalTheory GlobalTheory.DefiniteCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.DefiniteCheck.jm_const (n : ℕ) (s : Bool) :
    Formalism.REAL.Jm (fun _ : Fin n => s) = (if s then (1 : ℂ) else -1) • (1 : Matrix (Fin n) (Fin n) ℂ) := by sorry
