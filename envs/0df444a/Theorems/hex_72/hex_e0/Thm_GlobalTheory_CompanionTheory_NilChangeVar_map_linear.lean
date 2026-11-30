-- Prove2me | Theorems.hex_72.hex_e0.Thm_GlobalTheory_CompanionTheory_NilChangeVar_map_linear
-- name    : GlobalTheory.CompanionTheory.NilChangeVar.map_linear
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:17:47.169301+00:00
-- url     : https://prove2.me/theorems/72e04103-8b1a-5c2a-8cb9-271876b2ad96
-- title:
--   Nil Change Var: map linear
-- statement:
--   The Nil Change Var construction uses the map linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L137-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L137-L146

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilChangeVar
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

theorem GlobalTheory.CompanionTheory.NilChangeVar.map_linear (ν : Measure E) [ν.IsAddHaarMeasure] (L : E ≃ₗ[ℝ] E) :
    ∃ c : NNReal, c ≠ 0 ∧ Measure.map L ν = c • ν := by sorry
