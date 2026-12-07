-- Prove2me | Theorems.hex_c8.hex_45.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_tsum_int_split_622116ad8ee1
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_tsum_int_split_622116ad8ee1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:06.120661+00:00
-- url     : https://prove2.me/theorems/c84512c8-0d55-5c6f-91f7-a382e868cc61
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg tsum int split 622116ad8ee1: P2 M Ground Theory Heights  Heights Chowla Selberg tsum int split 622116ad8ee1
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg tsum int split 622116ad8ee1 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg tsum int split 622116ad8ee1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L51-L57

import Mathlib
import Definitions.hex_51.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
import Definitions.hex_5d.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerSplit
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
open Filter Topology
open scoped Real UpperHalfPlane ModularForm
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_tsum_int_split_622116ad8ee1 {f : ℤ → ℝ} (h : Summable f) :
    ∑' n : ℤ, f n = ∑' n : ℕ, f (n + 1) + f 0 + ∑' n : ℕ, f (-(n + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«tsum_int_split» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_tsum_int_split_622116ad8ee1
