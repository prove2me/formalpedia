-- Prove2me | Theorems.hex_d6.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_exists_eq_scaleLattice_1b0876c273b7
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_exists_eq_scaleLattice_1b0876c273b7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:28.134572+00:00
-- url     : https://prove2.me/theorems/d67fff6a-89e0-5f0b-8098-b0e4f5c4dce5
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean exists eq scale Lattice 1b0876c273b7: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean exists eq scale Lattice 1b0876c273b7
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean exists eq scale Lattice 1b0876c273b7 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean exists eq scale Lattice 1b0876c273b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L89-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L89-L107

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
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
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_exists_eq_scaleLattice_1b0876c273b7 (L : PeriodPair) :
    ∃ (τ : ℍ) (c : ℂ), c ≠ 0 ∧ L.lattice = scaleLattice c (latticeOfTau τ).lattice := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«exists_eq_scaleLattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_exists_eq_scaleLattice_1b0876c273b7
