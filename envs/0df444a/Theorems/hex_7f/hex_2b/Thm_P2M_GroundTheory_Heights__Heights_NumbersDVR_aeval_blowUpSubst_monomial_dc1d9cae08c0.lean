-- Prove2me | Theorems.hex_7f.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_monomial_dc1d9cae08c0
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_monomial_dc1d9cae08c0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:14:07.832484+00:00
-- url     : https://prove2.me/theorems/7f2bad1a-266a-4a84-bb91-b49d00db5256
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst monomial dc1d9cae08c0: P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst monomial dc1d9cae08c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst monomial dc1d9cae08c0 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst monomial dc1d9cae08c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L24-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L24-L49

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
variable {R : Type*} [CommRing R] {K : Type} [DecidableEq K] {ι : K → Type} {J : Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_monomial_dc1d9cae08c0 (P : Ideal (MRing ι R)) (u : J → MRing ι R)
    (d : (Σ o, extIdx ι J o) →₀ ℕ) (c : R) :
    aeval (blowUpSubst P u) (monomial d c) =
      Polynomial.C (blowUpEval P u (monomial d c)) *
        Polynomial.X ^ (Finsupp.weight (blockWeight (extIdx ι J)) d none) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«aeval_blowUpSubst_monomial» := P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_monomial_dc1d9cae08c0
