-- Prove2me | Theorems.hex_71.hex_99.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_sub_mem_dual_949fb871b5fa
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_sub_mem_dual_949fb871b5fa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:58:37.011246+00:00
-- url     : https://prove2.me/theorems/7199b75e-ff79-429a-b868-0614dc0aa3f7
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists sub mem dual 949fb871b5fa: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists sub mem dual 94
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists sub mem dual 949fb871b5fa construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists sub mem dual 949fb871b5fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L47-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L47-L100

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_sub_mem_dual_949fb871b5fa {F F' : HermLattice K i} (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {φc φ : Fin i → K} (hc : φc ∈ dualLattice F') (hc' : φc ∉ dualLattice F) (hφ : φ ∈ dualLattice F') :
    ∃ l : 𝓞 K, φ - (algebraMap (𝓞 K) K l) • φc ∈ dualLattice F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«exists_sub_mem_dual» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_sub_mem_dual_949fb871b5fa
