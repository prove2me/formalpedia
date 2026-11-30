-- Prove2me | Theorems.hex_a0.hex_97.Thm_GlobalTheory_TwoSidedInv_map_haar_eq_smul
-- name    : GlobalTheory.TwoSidedInv.map_haar_eq_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:46:22.424346+00:00
-- url     : https://prove2.me/theorems/a0972af2-e9f0-5361-ae39-e12ec0b81e92
-- title:
--   Two Sided Inv: map haar eq smul
-- statement:
--   The Two Sided Inv construction uses the map haar eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientMeasure.lean#L10-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientMeasure.lean#L10-L43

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

theorem GlobalTheory.TwoSidedInv.map_haar_eq_smul {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MulAction H X] [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] (x0 : X) (hcont : Continuous (fun p : H × X => p.1 • p.2))
    (htr : ∀ y : X, ∃ h : H, h • x0 = y) (hS : IsCompact (MulAction.stabilizer H x0 : Set H))
    (μ : Measure H) [μ.IsHaarMeasure] (ν : Measure X) [IsFiniteMeasureOnCompacts ν]
    (hinv : ∀ (h : H) (s : Set X), MeasurableSet s → ν ((fun y => h • y) ⁻¹' s) = ν s) (hne : ν ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ.map (fun h => h • x0) = c • ν := by sorry
