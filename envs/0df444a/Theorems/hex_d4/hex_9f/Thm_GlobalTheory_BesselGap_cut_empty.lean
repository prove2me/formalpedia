-- Prove2me | Theorems.hex_d4.hex_9f.Thm_GlobalTheory_BesselGap_cut_empty
-- name    : GlobalTheory.BesselGap.cut_empty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:53:57.106913+00:00
-- url     : https://prove2.me/theorems/d49ffca3-4d25-5c4b-bb84-c637c637ff19
-- title:
--   Bessel Gap: cut empty
-- statement:
--   The Bessel Gap construction uses the cut empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BesselPeriodPositionOneEqZero.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BesselPeriodPositionOneEqZero.lean#L123-L125

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory GlobalTheory.BesselGap
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.BesselGap.cut_empty (X : ThetaX D) (t j : ℕ) (hj : j < D.R.m) :
    IsEmpty ((cut X).Pos ((cut X).Xs t j) ((cut X).Ys t j) ((cut X).iXYs t j)) := by sorry
