-- Prove2me | Theorems.hex_6c.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_X_5039f75a0c45
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_X_5039f75a0c45
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:54.273568+00:00
-- url     : https://prove2.me/theorems/6c9bd1a3-b2ec-594c-a77e-988e42d81e92
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric is Lin At X 5039f75a0c45: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric is Lin At X 5039f75a0c45
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric is Lin At X 5039f75a0c45 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric is Lin At X 5039f75a0c45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L118-L121

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_X_5039f75a0c45 {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (s : T) :
    IsLinAt b' (X ⟨(), s⟩) (b' s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«isLinAt_X» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_X_5039f75a0c45
