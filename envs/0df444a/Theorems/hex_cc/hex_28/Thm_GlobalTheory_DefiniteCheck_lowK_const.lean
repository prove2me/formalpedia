-- Prove2me | Theorems.hex_cc.hex_28.Thm_GlobalTheory_DefiniteCheck_lowK_const
-- name    : GlobalTheory.DefiniteCheck.lowK_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:36:39.419058+00:00
-- url     : https://prove2.me/theorems/cc28299d-d21b-536c-b51d-18107cd0c86d
-- title:
--   Definite Check: low K const
-- statement:
--   The Definite Check construction uses the low K const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsGoodFamily.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsGoodFamily.lean#L23-L31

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

theorem GlobalTheory.DefiniteCheck.lowK_const (n : ℕ) (s : Bool) (lam : Fin n → ℝ) (a : Fin n) :
    Formalism.QuantumDeterminants.lowK (fun _ : Fin n => s) lam a = lam a - (((n : ℝ) - 1) / 2 - (a : ℕ)) := by sorry
