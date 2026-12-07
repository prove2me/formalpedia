-- Prove2me | Theorems.hex_80.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_span_neg_pair_81c469f68ca5
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_span_neg_pair_81c469f68ca5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:28.590485+00:00
-- url     : https://prove2.me/theorems/80a446f5-eb7b-5a31-8485-a2a237cedfe8
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean span neg pair 81c469f68ca5: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean span neg pair 81c469f68ca5
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean span neg pair 81c469f68ca5 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean span neg pair 81c469f68ca5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L85-L87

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_span_neg_pair_81c469f68ca5 (a b : ℂ) :
    Submodule.span ℤ {-a, b} = Submodule.span ℤ ({a, b} : Set ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«span_neg_pair» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_span_neg_pair_81c469f68ca5
