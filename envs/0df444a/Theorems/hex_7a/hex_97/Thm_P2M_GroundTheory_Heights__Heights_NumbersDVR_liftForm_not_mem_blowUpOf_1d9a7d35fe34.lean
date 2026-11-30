-- Prove2me | Theorems.hex_7a.hex_97.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_not_mem_blowUpOf_1d9a7d35fe34
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_not_mem_blowUpOf_1d9a7d35fe34
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T18:11:04.173138+00:00
-- url     : https://prove2.me/theorems/7a97164e-f310-4260-9660-1db8bbaacd80
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR lift Form not mem blow Up Of 1d9a7d35fe34: P2 M Ground Theory Heights  Heights Numbers DVR lift Form not mem blow Up Of 1d9a7d35fe34
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR lift Form not mem blow Up Of 1d9a7d35fe34 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR lift Form not mem blow Up Of 1d9a7d35fe34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/LiftFormNotMemBlowUpOf.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/LiftFormNotMemBlowUpOf.lean#L61-L65

import Mathlib
import Definitions.hex_51.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisAlt
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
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
universe u
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {R : Type*} [CommRing R]
variable {J : Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_not_mem_blowUpOf_1d9a7d35fe34 {P : Ideal (MRing ι R)} {u : J → MRing ι R} {p : MRing ι R}
    (h : p ∉ P) : liftForm (J := J) p ∉ blowUpOf P u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«liftForm_not_mem_blowUpOf» := P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_not_mem_blowUpOf_1d9a7d35fe34
