-- Prove2me | Theorems.hex_cd.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Comb_IsAlt_mul_symm_37e73d51bc65
-- name    : P2M_GroundTheory_Heights__Heights_RestTerms_Comb_IsAlt_mul_symm_37e73d51bc65
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:18:39.959326+00:00
-- url     : https://prove2.me/theorems/cd1ebb47-8f22-4f91-bb43-bc7bfa07591c
-- title:
--   P2 M Ground Theory Heights  Heights Rest Terms Comb Is Alt mul symm 37e73d51bc65: P2 M Ground Theory Heights  Heights Rest Terms Comb Is Alt mul symm 37e73d51bc65
-- statement:
--   The P2 M Ground Theory Heights  Heights Rest Terms Comb Is Alt mul symm 37e73d51bc65 construction uses the P2 M Ground Theory Heights  Heights Rest Terms Comb Is Alt mul symm 37e73d51bc65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/AltCoeff.lean#L173-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/AltCoeff.lean#L173-L176

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_04.hex_97.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VandermondeOfEqDet
import Definitions.hex_35.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_AltCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms GroundTheory.Heights₂.Heights.RestTerms.Comb
open MvPolynomial Finset Equiv
noncomputable section
variable {m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_RestTerms_Comb_IsAlt_mul_symm_37e73d51bc65 {P S : MvPolynomial (Fin m) ℚ} (hP : IsAlt P) (hS : S.IsSymmetric) :
    IsAlt (P * S) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RestTerms».«Comb».«IsAlt».«mul_symm» := P2M_GroundTheory_Heights__Heights_RestTerms_Comb_IsAlt_mul_symm_37e73d51bc65
