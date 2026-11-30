-- Prove2me | Theorems.hex_8d.hex_54.Thm_GlobalTheory_LiftPole_isOpen_re_gt
-- name    : GlobalTheory.LiftPole.isOpen_re_gt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:12:00.930131+00:00
-- url     : https://prove2.me/theorems/8d54f590-f9ac-5175-a2bb-f7fab165f393
-- title:
--   Lift Pole: is Open re gt
-- statement:
--   The Lift Pole construction uses the is Open re gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L12-L13

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftPole
open scoped Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift

theorem GlobalTheory.LiftPole.isOpen_re_gt (σ : ℝ) : IsOpen {s : ℂ | σ < s.re} := by sorry
