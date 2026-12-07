-- Prove2me | Theorems.hex_88.hex_12.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_divPoint_bd49d4201cd9
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_divPoint_bd49d4201cd9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:28.205714+00:00
-- url     : https://prove2.me/theorems/8812d819-19d0-51fb-88ba-47b62a451f2a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg coe div Point bd49d4201cd9: P2 M Ground Theory Heights  Heights Chowla Selberg coe div Point bd49d4201cd9
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg coe div Point bd49d4201cd9 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg coe div Point bd49d4201cd9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/HeckeRatios.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/HeckeRatios.lean#L20-L22

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_ed.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatios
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
open UpperHalfPlane ModularForm
open scoped Real
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_divPoint_bd49d4201cd9 (n : ℕ+) (a : ℕ) (τ : ℍ) : (divPoint n a τ : ℂ) = ((a : ℂ) + τ) / n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«coe_divPoint» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_divPoint_bd49d4201cd9
