-- Prove2me | Theorems.hex_c9.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_CotangentSum_pair_identity_df98485e8b0b
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_CotangentSum_pair_identity_df98485e8b0b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:12.644539+00:00
-- url     : https://prove2.me/theorems/c91df3e7-3d81-5de7-9cfd-bfd605362ea5
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Cotangent Sum pair identity df98485e8b0b: P2 M Ground Theory Heights  Heights Chowla Selberg Cotangent Sum pair identity df98485e8b0b
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Cotangent Sum pair identity df98485e8b0b construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Cotangent Sum pair identity df98485e8b0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PCotangentSum.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PCotangentSum.lean#L10-L15

import Mathlib
import Definitions.hex_02.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_CotangentSumStatement
import Definitions.hex_da.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PCotangentSum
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
open Complex ComplexConjugate
open scoped Real

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_CotangentSum_pair_identity_df98485e8b0b (w w' N : ℂ) (h1 : w + N ≠ 0) (h2 : w - N ≠ 0)
    (h3 : w' + N ≠ 0) (h4 : w' - N ≠ 0) (h5 : w - w' ≠ 0) :
    ((w + N) * (w' + N))⁻¹ + ((w - N) * (w' - N))⁻¹ =
      (w - w')⁻¹ * ((1 / (w' - N) + 1 / (w' + N)) - (1 / (w - N) + 1 / (w + N))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«CotangentSum».«pair_identity» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_CotangentSum_pair_identity_df98485e8b0b
