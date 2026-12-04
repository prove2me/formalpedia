-- Prove2me | Theorems.hex_7e.hex_77.Thm_GlobalTheory_Proof_RealFockActionTwistedOperators_thetaKO_mul_right
-- name    : GlobalTheory.Proof.RealFockActionTwistedOperators.thetaKO_mul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:40:17.65157+00:00
-- url     : https://prove2.me/theorems/7e7785ed-9e11-5116-a50c-53bb2425c25e
-- title:
--   Real Fock Action Twisted Operators: theta KO mul right
-- statement:
--   The Real Fock Action Twisted Operators construction uses the theta KO mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealFockAction.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealFockAction.lean#L23-L28

import Mathlib
import Definitions.hex_82.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealActionRational
import Definitions.hex_12.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealFockAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.RealFockActionTwistedOperators
open GlobalTheory.IndefiniteRowSideFullHecke.RealActionRational

theorem GlobalTheory.Proof.RealFockActionTwistedOperators.thetaKO_mul_right {D : D7} {S T : HSp D} (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))
    (f : WO S T → ℂ) (h u : GA D S) (g : GA D T) :
    thetaKO om (h * u) g f = thetaKO om h g (om (u, 1) f) := by sorry
