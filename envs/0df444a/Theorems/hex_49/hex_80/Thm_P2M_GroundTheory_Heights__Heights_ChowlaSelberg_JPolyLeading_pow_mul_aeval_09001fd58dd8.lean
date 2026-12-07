-- Prove2me | Theorems.hex_49.hex_80.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_pow_mul_aeval_09001fd58dd8
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_pow_mul_aeval_09001fd58dd8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:42.946694+00:00
-- url     : https://prove2.me/theorems/4980f55a-3c93-5d15-94dd-b77c5a07dda7
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading pow mul aeval 09001fd58dd8: P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading pow mul aeval 09001fd58dd8
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading pow mul aeval 09001fd58dd8 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading pow mul aeval 09001fd58dd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PJPolyLeading.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PJPolyLeading.lean#L34-L44

import Mathlib
import Definitions.hex_0c.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_JPolyLeading
import Definitions.hex_99.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PJQExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
import Definitions.hex_62.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PJPolyLeading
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
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_pow_mul_aeval_09001fd58dd8 (Q : ℤ[X]) (q x : ℂ) :
    q ^ Q.natDegree * aeval x Q = JPolyLeading.homog Q (q * x, q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«JPolyLeading».«pow_mul_aeval» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_pow_mul_aeval_09001fd58dd8
