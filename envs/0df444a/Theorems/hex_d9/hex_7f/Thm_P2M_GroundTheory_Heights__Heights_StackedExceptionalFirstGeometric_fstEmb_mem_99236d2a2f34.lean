-- Prove2me | Theorems.hex_d9.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_mem_99236d2a2f34
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_mem_99236d2a2f34
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:52.32199+00:00
-- url     : https://prove2.me/theorems/d97fcbb8-a503-5b51-a8de-8da403b39459
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb mem 99236d2a2f34: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb mem 99236d2a2f34
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb mem 99236d2a2f34 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb mem 99236d2a2f34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L169-L172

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_mem_99236d2a2f34 {F' : HermLattice K i} {b' : Module.Basis T ℤ (dualLattice F')} (a : T → ℤ)
    {f : MRing (dualBlocks T)} (hf : f ∈ dualIdeal b') : fstEmb f ∈ stackedGraph b' a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«fstEmb_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_mem_99236d2a2f34
