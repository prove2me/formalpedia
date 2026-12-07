-- Prove2me | Theorems.hex_ba.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_eq_9412dec43514
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_eq_9412dec43514
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:03.112183+00:00
-- url     : https://prove2.me/theorems/ba93229b-3f45-548a-a3c6-69c8c3234683
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term eq 9412dec43514: P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term eq 9412dec43514
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term eq 9412dec43514 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Term eq 9412dec43514 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L12-L18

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_eq_9412dec43514 (τ : ℍ) {s : ℝ} (hs : 0 < s) (p : ℤ × ℤ) :
    (if p = 0 then 0 else τ.im ^ s / ‖(p.1 : ℂ) * τ + p.2‖ ^ (2 * s)) =
      τ.im ^ s / ‖(p.1 : ℂ) * τ + p.2‖ ^ (2 * s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«kroneckerTerm_eq» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_eq_9412dec43514
