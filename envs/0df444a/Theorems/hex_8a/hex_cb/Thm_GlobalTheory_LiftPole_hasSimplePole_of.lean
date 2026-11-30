-- Prove2me | Theorems.hex_8a.hex_cb.Thm_GlobalTheory_LiftPole_hasSimplePole_of
-- name    : GlobalTheory.LiftPole.hasSimplePole_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:10:52.659147+00:00
-- url     : https://prove2.me/theorems/8acb2ef1-a251-5492-8275-434458c3cbb3
-- title:
--   Lift Pole: has Simple Pole of
-- statement:
--   The Lift Pole construction uses the has Simple Pole of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L15-L28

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

theorem GlobalTheory.LiftPole.hasSimplePole_of {Λ G : ℂ → ℂ} {s₀ : ℂ} (hG : AnalyticAt ℂ G s₀) (h0 : G s₀ ≠ 0)
    (h : ∀ᶠ s in 𝓝[≠] s₀, Λ s = (s - s₀)⁻¹ * G s) : HasSimplePole Λ s₀ := by sorry
