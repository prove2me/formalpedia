-- Prove2me | Theorems.hex_63.hex_09.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_integral_eval_pderiv_fst_dc8c6222a8cd
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_integral_eval_pderiv_fst_dc8c6222a8cd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:51:42.661559+00:00
-- url     : https://prove2.me/theorems/6309fde7-e93f-4dc2-b544-0033f5ba2649
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles integral eval pderiv fst dc8c6222a8cd: P2 M Ground Theory Heights  Heights Flag Bundles integral eval pderiv fst dc8c6222a8cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles integral eval pderiv fst dc8c6222a8cd construction uses the P2 M Ground Theory Heights  Heights Flag Bundles integral eval pderiv fst dc8c6222a8cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L62-L65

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_integral_eval_pderiv_fst_dc8c6222a8cd (P : MvPolynomial (Fin 2) ℝ) (t a b : ℝ) :
    ∫ u in a..b, eval ![u, t] (pderiv 0 P) = eval ![b, t] P - eval ![a, t] P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«integral_eval_pderiv_fst» := P2M_GroundTheory_Heights__Heights_FlagBundles_integral_eval_pderiv_fst_dc8c6222a8cd
