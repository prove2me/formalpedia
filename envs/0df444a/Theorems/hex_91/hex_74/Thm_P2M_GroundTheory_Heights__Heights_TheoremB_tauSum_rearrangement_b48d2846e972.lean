-- Prove2me | Theorems.hex_91.hex_74.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_tauSum_rearrangement_b48d2846e972
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_tauSum_rearrangement_b48d2846e972
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:55:12.198334+00:00
-- url     : https://prove2.me/theorems/917402fc-3741-4cc6-892e-153058d736d4
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B tau Sum rearrangement b48d2846e972: P2 M Ground Theory Heights  Heights Theorem B tau Sum rearrangement b48d2846e972
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B tau Sum rearrangement b48d2846e972 construction uses the P2 M Ground Theory Heights  Heights Theorem B tau Sum rearrangement b48d2846e972 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/TauSumRearrangement.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/TauSumRearrangement.lean#L11-L17

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_6d.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_TauSumRearrangement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset

theorem P2M_GroundTheory_Heights__Heights_TheoremB_tauSum_rearrangement_b48d2846e972 {ι : Type*} (s : Finset ι) (a c e : ℝ) (al be sh tot : ι → ℝ) :
    ∑ τ ∈ s, (((a - al τ) - (c - be τ)) * sh τ + (e - be τ) * tot τ) =
      (a - c) * ∑ τ ∈ s, sh τ + e * ∑ τ ∈ s, tot τ - ∑ τ ∈ s, (al τ - be τ) * sh τ -
        ∑ τ ∈ s, be τ * tot τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«tauSum_rearrangement» := P2M_GroundTheory_Heights__Heights_TheoremB_tauSum_rearrangement_b48d2846e972
