-- Prove2me | Theorems.hex_b8.hex_53.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_IsLinAt_sub_db7695bc9a77
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_IsLinAt_sub_db7695bc9a77
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:59:29.618472+00:00
-- url     : https://prove2.me/theorems/b8534346-365b-4899-9b7c-4513544094a8
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric Is Lin At sub db7695bc9a77: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric Is Lin At sub db7695bc9a77
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric Is Lin At sub db7695bc9a77 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric Is Lin At sub db7695bc9a77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L123-L125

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_IsLinAt_sub_db7695bc9a77 {F' : HermLattice K i} {b' : Module.Basis T ℤ (dualLattice F')} {f g : MRing (dualBlocks T)}
    {v w : Fin i → K} (hf : IsLinAt b' f v) (hg : IsLinAt b' g w) : IsLinAt b' (f - g) (v - w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«IsLinAt».«sub» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_IsLinAt_sub_db7695bc9a77
