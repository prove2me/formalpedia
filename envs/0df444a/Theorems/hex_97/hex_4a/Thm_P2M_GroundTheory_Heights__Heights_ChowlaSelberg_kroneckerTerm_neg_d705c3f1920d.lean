-- Prove2me | Theorems.hex_97.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_neg_d705c3f1920d
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_neg_d705c3f1920d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:18.162273+00:00
-- url     : https://prove2.me/theorems/974a2acd-966c-574f-89a0-8c6934c74cd5
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term neg d705c3f1920d: P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term neg d705c3f1920d
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term neg d705c3f1920d construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term neg d705c3f1920d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L46-L49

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_neg_d705c3f1920d (τ : ℍ) (s : ℝ) (m n : ℤ) :
    τ.im ^ s / ‖((-m : ℤ) : ℂ) * τ + ((-n : ℤ) : ℂ)‖ ^ (2 * s) =
      τ.im ^ s / ‖(m : ℂ) * τ + n‖ ^ (2 * s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«kroneckerTerm_neg» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_neg_d705c3f1920d
