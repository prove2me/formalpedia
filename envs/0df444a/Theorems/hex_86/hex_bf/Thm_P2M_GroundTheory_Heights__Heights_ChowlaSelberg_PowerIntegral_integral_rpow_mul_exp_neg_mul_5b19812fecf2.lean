-- Prove2me | Theorems.hex_86.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PowerIntegral_integral_rpow_mul_exp_neg_mul_5b19812fecf2
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PowerIntegral_integral_rpow_mul_exp_neg_mul_5b19812fecf2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:07.47205+00:00
-- url     : https://prove2.me/theorems/86bf4189-c8d9-59be-878c-7040a28b3448
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Power Integral integral rpow mul exp neg mul 5b19812fecf2: P2 M Ground Theory Heights  Heights Chowla Selberg Power Integral integral rpow mul exp ne
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Power Integral integral rpow mul exp neg mul 5b19812fecf2 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Power Integral integral rpow mul exp neg mul 5b19812fecf2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPowerIntegral.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPowerIntegral.lean#L11-L20

import Mathlib
import Definitions.hex_20.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PowerIntegralStatement
import Definitions.hex_ec.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPowerIntegral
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
open MeasureTheory Set Real
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PowerIntegral_integral_rpow_mul_exp_neg_mul_5b19812fecf2 {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * exp (-(c * u)) = c ^ (-s) * Gamma s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«PowerIntegral».«integral_rpow_mul_exp_neg_mul» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PowerIntegral_integral_rpow_mul_exp_neg_mul_5b19812fecf2
