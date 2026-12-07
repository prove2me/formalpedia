-- Prove2me | Theorems.hex_b9.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_mul_scaleLattice_6689e5350d35
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_mul_scaleLattice_6689e5350d35
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:53.908353+00:00
-- url     : https://prove2.me/theorems/b9f597c9-2a60-5adc-8ee5-ad748d5f7378
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle mul scale Lattice 6689e5350d35: P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle mul scale Lattice 6689e5350d35
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle mul scale Lattice 6689e5350d35 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle mul scale Lattice 6689e5350d35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/WCocycleFull.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/WCocycleFull.lean#L33-L44

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
import Definitions.hex_79.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_WCocycleFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open GroundTheory.Heights₂.Heights.ChowlaSelberg.WCocycle

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_mul_scaleLattice_6689e5350d35 (c : ℂ) (M N : Submodule ℤ ℂ) :
    M * scaleLattice c N = scaleLattice c (M * N) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«WCocycle».«mul_scaleLattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_mul_scaleLattice_6689e5350d35
