-- Prove2me | Theorems.hex_80.hex_e8.Thm_GlobalTheory_covolume_eq_sqrt_det_gram
-- name    : GlobalTheory.covolume_eq_sqrt_det_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T22:14:36.763919+00:00
-- url     : https://prove2.me/theorems/80e85a21-15d0-4255-8a8d-455ff7069916
-- title:
--   Global Theory: covolume eq sqrt det gram
-- statement:
--   The Global Theory construction uses the covolume eq sqrt det gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/LinearIndependentRealOfIntOfDiscrete.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/LinearIndependentRealOfIntOfDiscrete.lean#L102-L110

import Mathlib
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder InnerProductSpace MatrixOrder
open Module Submodule MeasureTheory Matrix
open GlobalTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
variable [MeasurableSpace E] [BorelSpace E]

theorem GlobalTheory.covolume_eq_sqrt_det_gram [DecidableEq ι] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (b : Basis ι ℤ L) :
    ZLattice.covolume L = √(gram ℝ fun i ↦ (b i : E)).det := by sorry
