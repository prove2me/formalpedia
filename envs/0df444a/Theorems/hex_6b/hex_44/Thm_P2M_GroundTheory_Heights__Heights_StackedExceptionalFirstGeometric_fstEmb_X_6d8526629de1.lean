-- Prove2me | Theorems.hex_6b.hex_44.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_X_6d8526629de1
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_X_6d8526629de1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:57:47.085893+00:00
-- url     : https://prove2.me/theorems/6b44655a-b2f0-5b98-99c2-4ac4be6c16b1
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb X 6d8526629de1: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb X 6d8526629de1
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb X 6d8526629de1 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb X 6d8526629de1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L174-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L174-L175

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_X_6d8526629de1 (s : T) : fstEmb (X ⟨(), s⟩ : MRing (dualBlocks T)) = graphFirst s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«fstEmb_X» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_X_6d8526629de1
