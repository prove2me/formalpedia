-- Prove2me | Theorems.hex_7c.hex_dc.Thm_GlobalTheory_RootEx_exists_finset_eq_sum_indicator_of_periodic
-- name    : GlobalTheory.RootEx.exists_finset_eq_sum_indicator_of_periodic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:11:49.187674+00:00
-- url     : https://prove2.me/theorems/7cdcc7a8-f084-4282-86c5-0a898a5ff6f9
-- title:
--   Root Ex: exists finset eq sum indicator of periodic
-- statement:
--   The Root Ex construction uses the exists finset eq sum indicator of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsFinsetEqSumIndicatorOfPeriodic.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsFinsetEqSumIndicatorOfPeriodic.lean#L8-L44

import Mathlib
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatMatrixExistsOpenAddSubgroupInvaria
import Definitions.hex_08.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetEqSumIndicatorOfPeriodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil
open scoped Topology
open GlobalTheory GlobalTheory.RootEx

theorem GlobalTheory.RootEx.exists_finset_eq_sum_indicator_of_periodic {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {Φ : X → ℂ} (hcs : IsCompact (tsupport Φ)) (V : AddSubgroup X)
    (hV : IsOpen (V : Set X)) (hper : ∀ x, ∀ y ∈ V, Φ (x + y) = Φ x) :
    ∃ s : Finset X, ∀ t, Φ t = ∑ a ∈ s, Φ a * (V : Set X).indicator (fun _ => (1 : ℂ)) (t - a) := by sorry
