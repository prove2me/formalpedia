-- Prove2me | Theorems.hex_7a.hex_a5.Thm_GlobalTheory_TwoSidedInv_map_mul_right_compact
-- name    : GlobalTheory.TwoSidedInv.map_mul_right_compact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:46:27.297099+00:00
-- url     : https://prove2.me/theorems/7aa5d0de-4077-5ffd-bb8e-648b49fc27cf
-- title:
--   Two Sided Inv: map mul right compact
-- statement:
--   The Two Sided Inv construction uses the map mul right compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientMeasure.lean#L45-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientMeasure.lean#L45-L71

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_c4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegrationFormulaOrbit
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open GlobalTheory GlobalTheory.TwoSidedInv

theorem GlobalTheory.TwoSidedInv.map_mul_right_compact {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group K]
    [TopologicalSpace K] [CompactSpace K] (κ : K →* G) (hκ : Continuous κ) (μ : Measure G) [μ.IsHaarMeasure] (k : K) :
    μ.map (fun x => x * κ k) = μ := by sorry
