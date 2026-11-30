-- Prove2me | Theorems.hex_5d.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_length_rootList_9b72dc9ead79
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_length_rootList_9b72dc9ead79
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:03.799456+00:00
-- url     : https://prove2.me/theorems/5d9ddcbc-180a-5595-9124-3634fdfef448
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof length root List 9b72dc9ead79: P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof length root List 9b72dc9ead79
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof length root List 9b72dc9ead79 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof length root List 9b72dc9ead79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHsymmShift.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHsymmShift.lean#L25-L28

import Mathlib
import Definitions.hex_fd.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsHsymmShift
import Definitions.hex_82.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PNumericalSegre
import Definitions.hex_4c.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_RingKrullDimQuotComapRename
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_b0.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHsymmShift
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
open GroundTheory.Heights₂.Heights.NumbersDVR.HsymmShiftProof
open NumericalSegreProof
variable {F : Type u} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)]
omit [Fintype K] [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_length_rootList_9b72dc9ead79 {n : ℕ} (x : Fin n → K → ℤ) (α : Fin n → ℕ) :
    (rootList x α).length = ∑ i, α i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«HsymmShiftProof».«length_rootList» := P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_length_rootList_9b72dc9ead79
