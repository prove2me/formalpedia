-- Prove2me | Theorems.hex_b5.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_PGaussDetFactor_rpow_neg_half_sq_9e88fb0bb258
-- name    : P2M_GroundTheory_Heights__Heights_PGaussDetFactor_rpow_neg_half_sq_9e88fb0bb258
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T04:13:58.508478+00:00
-- url     : https://prove2.me/theorems/b56cadc9-ca3d-4202-a969-edaac898431b
-- title:
--   P2 M Ground Theory Heights  Heights PGauss Det Factor rpow neg half sq 9e88fb0bb258: P2 M Ground Theory Heights  Heights PGauss Det Factor rpow neg half sq 9e88fb0bb258
-- statement:
--   The P2 M Ground Theory Heights  Heights PGauss Det Factor rpow neg half sq 9e88fb0bb258 construction uses the P2 M Ground Theory Heights  Heights PGauss Det Factor rpow neg half sq 9e88fb0bb258 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PGaussDetFactor.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PGaussDetFactor.lean#L9-L12

import Mathlib
import Definitions.hex_ff.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGauss
import Definitions.hex_09.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGaussDetFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.PGaussDetFactor

theorem P2M_GroundTheory_Heights__Heights_PGaussDetFactor_rpow_neg_half_sq_9e88fb0bb258 {d : ℝ} (hd : 0 < d) : (d ^ (-(1 / 2 : ℝ))) ^ 2 = d⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PGaussDetFactor».«rpow_neg_half_sq» := P2M_GroundTheory_Heights__Heights_PGaussDetFactor_rpow_neg_half_sq_9e88fb0bb258
