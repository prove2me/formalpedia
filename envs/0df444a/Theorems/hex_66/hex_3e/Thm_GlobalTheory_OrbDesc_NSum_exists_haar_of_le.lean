-- Prove2me | Theorems.hex_66.hex_3e.Thm_GlobalTheory_OrbDesc_NSum_exists_haar_of_le
-- name    : GlobalTheory.OrbDesc.NSum.exists_haar_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:20.075047+00:00
-- url     : https://prove2.me/theorems/663efbe9-611f-561a-90cc-56ce870c22bc
-- title:
--   NSum: exists haar of le
-- statement:
--   The NSum construction uses the exists haar of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L90-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L90-L111

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_df.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc GlobalTheory.OrbDesc.NSum

theorem GlobalTheory.OrbDesc.NSum.exists_haar_of_le (V : Type) [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [LocallyCompactSpace V] [m : MeasurableSpace V] [MeasurableAdd V] (hle : m ≤ borel V)
    (hc : ∀ C : Set V, IsCompact C → ∃ D : Set V, C ⊆ D ∧ IsCompact D ∧ MeasurableSet D) :
    ∃ μ : Measure V, μ.IsAddHaarMeasure := by sorry
