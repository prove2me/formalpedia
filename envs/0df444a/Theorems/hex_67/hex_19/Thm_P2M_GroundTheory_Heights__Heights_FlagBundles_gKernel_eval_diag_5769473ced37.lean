-- Prove2me | Theorems.hex_67.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_eval_diag_5769473ced37
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_eval_diag_5769473ced37
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:41:11.500304+00:00
-- url     : https://prove2.me/theorems/67190e7d-5f01-41c0-beb1-93a759f0897f
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles g Kernel eval diag 5769473ced37: P2 M Ground Theory Heights  Heights Flag Bundles g Kernel eval diag 5769473ced37
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles g Kernel eval diag 5769473ced37 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles g Kernel eval diag 5769473ced37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L72-L79

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_61.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGHatIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_eval_diag_5769473ced37 (k : ℕ) (c : ℝ) : eval ![c, c] (gKernel ℝ k) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«gKernel_eval_diag» := P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_eval_diag_5769473ced37
