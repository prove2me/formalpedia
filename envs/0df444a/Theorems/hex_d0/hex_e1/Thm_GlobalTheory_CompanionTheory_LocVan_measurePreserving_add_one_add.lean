-- Prove2me | Theorems.hex_d0.hex_e1.Thm_GlobalTheory_CompanionTheory_LocVan_measurePreserving_add_one_add
-- name    : GlobalTheory.CompanionTheory.LocVan.measurePreserving_add_one_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:31:46.624418+00:00
-- url     : https://prove2.me/theorems/d0e1ef3b-8975-4c4c-a233-38aceeaa39b1
-- title:
--   Loc Van: measure Preserving add one add
-- statement:
--   The Loc Van construction uses the measure Preserving add one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilradicalTranslationMeasurePreserving.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilradicalTranslationMeasurePreserving.lean#L21-L31

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_8e.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalTranslationMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan

theorem GlobalTheory.CompanionTheory.LocVan.measurePreserving_add_one_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
    [ν.IsAddHaarMeasure] (M : E →ₗ[ℝ] E) (hM : M * M = 0) (Y : E) :
    MeasurePreserving (fun X => Y + (1 + M) X) ν ν := by sorry
