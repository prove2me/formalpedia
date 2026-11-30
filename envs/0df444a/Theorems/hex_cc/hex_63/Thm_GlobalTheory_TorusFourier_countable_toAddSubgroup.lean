-- Prove2me | Theorems.hex_cc.hex_63.Thm_GlobalTheory_TorusFourier_countable_toAddSubgroup
-- name    : GlobalTheory.TorusFourier.countable_toAddSubgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:07:52.572571+00:00
-- url     : https://prove2.me/theorems/cc635da4-2162-4fe7-9dca-8ba0dbc379ec
-- title:
--   Torus Fourier: countable to Add Subgroup
-- statement:
--   The Torus Fourier construction uses the countable to Add Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L195-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L195-L196

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
omit [MeasurableSpace W] [BorelSpace W]

theorem GlobalTheory.TorusFourier.countable_toAddSubgroup (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] :
    Countable L.toAddSubgroup := by sorry
