-- Prove2me | Theorems.hex_da.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_scaledPair_lattice_b96e52891f9b
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_scaledPair_lattice_b96e52891f9b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:50.026749+00:00
-- url     : https://prove2.me/theorems/da4b0547-1695-5c3a-9cf9-56e00f7ae626
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean scaled Pair lattice b96e52891f9b: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean scaled Pair lattice b96e52891f9b
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean scaled Pair lattice b96e52891f9b construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean scaled Pair lattice b96e52891f9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L47-L49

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_scaledPair_lattice_b96e52891f9b (c : ℂ) (hc : c ≠ 0) (τ : ℍ) :
    (scaledPair c hc τ).lattice = scaleLattice c (latticeOfTau τ).lattice := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«scaledPair_lattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_scaledPair_lattice_b96e52891f9b
