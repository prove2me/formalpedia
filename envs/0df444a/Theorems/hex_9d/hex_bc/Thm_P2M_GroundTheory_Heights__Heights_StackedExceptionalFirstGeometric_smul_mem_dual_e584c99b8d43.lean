-- Prove2me | Theorems.hex_9d.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:42.62889+00:00
-- url     : https://prove2.me/theorems/9dbc42c0-fec4-59fe-b0f1-f04eeb305bb6
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric smul mem dual e584c99b8d43: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric smul mem dual e584c99b8d43
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric smul mem dual e584c99b8d43 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric smul mem dual e584c99b8d43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L16-L21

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43 (F : HermLattice K i) (μ : 𝓞 K) {φ : Fin i → K} (hφ : φ ∈ dualLattice F) :
    (algebraMap (𝓞 K) K μ) • φ ∈ dualLattice F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«smul_mem_dual» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43
