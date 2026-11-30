-- Prove2me | Theorems.hex_bf.hex_54.Thm_GlobalTheory_CompanionTheory_NilChangeVar_map_shear
-- name    : GlobalTheory.CompanionTheory.NilChangeVar.map_shear
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:04.453125+00:00
-- url     : https://prove2.me/theorems/bf54f137-56d6-5024-82fe-7322e31f3016
-- title:
--   Nil Change Var: map shear
-- statement:
--   The Nil Change Var construction uses the map shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L94-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L94-L135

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

theorem GlobalTheory.CompanionTheory.NilChangeVar.map_shear (ν : Measure E) [ν.IsAddHaarMeasure] (F : Submodule ℝ E) (P : E → E) (hc : Continuous P)
    (hF : ∀ x, P x ∈ F) (hinv : ∀ x, ∀ y ∈ F, P (x + y) = P x) :
    Measure.map (fun x => x + P x) ν = ν := by sorry
