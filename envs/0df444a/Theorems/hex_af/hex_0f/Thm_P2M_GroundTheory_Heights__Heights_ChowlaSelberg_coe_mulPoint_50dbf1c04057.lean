-- Prove2me | Theorems.hex_af.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_mulPoint_50dbf1c04057
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_mulPoint_50dbf1c04057
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:48.165568+00:00
-- url     : https://prove2.me/theorems/af0fb5fb-66de-512f-aea7-e04bbfd44107
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg coe mul Point 50dbf1c04057: P2 M Ground Theory Heights  Heights Chowla Selberg coe mul Point 50dbf1c04057
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg coe mul Point 50dbf1c04057 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg coe mul Point 50dbf1c04057 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/HeckeRatios.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/HeckeRatios.lean#L17-L18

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_mulPoint_50dbf1c04057 (n : ℕ+) (τ : ℍ) : (mulPoint n τ : ℂ) = (n : ℂ) * τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«coe_mulPoint» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_mulPoint_50dbf1c04057
