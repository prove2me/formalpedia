-- Prove2me | Theorems.hex_79.hex_dc.Thm_GlobalTheory_LiftPole_eventuallyEq_of_isZetaCont
-- name    : GlobalTheory.LiftPole.eventuallyEq_of_isZetaCont
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:10:40.389225+00:00
-- url     : https://prove2.me/theorems/79dc010f-a500-5f81-a6d8-878c447c4335
-- title:
--   Lift Pole: eventually Eq of is Zeta Cont
-- statement:
--   The Lift Pole construction uses the eventually Eq of is Zeta Cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L46-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L46-L60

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
variable {K : Type} [Field K] [NumberField K] {T : Set (HeightOneSpectrum (𝓞 K))}

theorem GlobalTheory.LiftPole.eventuallyEq_of_isZetaCont {Z Z' : ℂ → ℂ} (h : IsZetaCont T Z) (h' : IsZetaCont T Z') (x : ℂ) :
    ∀ᶠ s in 𝓝[≠] x, Z s = Z' s := by sorry
