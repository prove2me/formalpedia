-- Prove2me | Theorems.hex_93.hex_9e.Thm_GlobalTheory_HWL_SeriesEval_exists_ev
-- name    : GlobalTheory.HWL.SeriesEval.exists_ev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:18:26.59319+00:00
-- url     : https://prove2.me/theorems/939e3232-d3e8-5434-8771-712e98757529
-- title:
--   Series Eval: exists ev
-- statement:
--   The Series Eval construction uses the exists ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueEv.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueEv.lean#L50-L59

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.SeriesEval
open PowerSeries IsLocalRing Filter Topology
variable {O : Type*} [CommRing O] [IsLocalRing O]
variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
variable {L : Type*} [CommRing L] [Algebra O L]

theorem GlobalTheory.HWL.SeriesEval.exists_ev {c : O} (hc : c ∈ maximalIdeal O) (x : L⟦X⟧)
    (hx : constantCoeff x = algebraMap O L c) : ∃ ev : O⟦X⟧ →ₐ[O] L⟦X⟧, ev X = x := by sorry
