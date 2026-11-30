-- Prove2me | Theorems.hex_69.hex_74.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_formCoord_smul_548684b34c2e
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_formCoord_smul_548684b34c2e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:57:42.586992+00:00
-- url     : https://prove2.me/theorems/6974a3cd-c308-5443-92a5-a5880a988e03
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric form Coord smul 548684b34c2e: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric form Coord smul 548684b34c
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric form Coord smul 548684b34c2e construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric form Coord smul 548684b34c2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L108-L112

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_formCoord_smul_548684b34c2e (c : K) (v : Fin i → K) :
    formCoord (c • v) = algebraMap (MvPolynomial (Fin i) K) (ProjField K i) (C c) * formCoord v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«formCoord_smul» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_formCoord_smul_548684b34c2e
