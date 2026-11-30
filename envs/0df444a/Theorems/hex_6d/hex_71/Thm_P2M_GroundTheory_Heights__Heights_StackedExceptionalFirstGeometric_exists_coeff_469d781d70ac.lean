-- Prove2me | Theorems.hex_6d.hex_71.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_469d781d70ac
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_469d781d70ac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:52.669286+00:00
-- url     : https://prove2.me/theorems/6d71fa40-1ccd-52e6-a0f8-cd73d1850cbc
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists coeff 469d781d70ac: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists coeff 469d781d70ac
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists coeff 469d781d70ac construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists coeff 469d781d70ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L190-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L190-L195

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_469d781d70ac {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) {φ : Fin i → K}
    (hφ : φ ∈ dualLattice F') : ∃ n : T → ℤ, ∑ s, n s • (b' s : Fin i → K) = φ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«exists_coeff» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_469d781d70ac
