-- Prove2me | Theorems.hex_8d.hex_04.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_perm_882f552d5e92
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_perm_882f552d5e92
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:46.041666+00:00
-- url     : https://prove2.me/theorems/8d04b8f1-da58-596a-b70d-13f26340b206
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H perm 882f552d5e92: P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H perm 882f552d5e92
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H perm 882f552d5e92 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H perm 882f552d5e92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHsymmShift.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHsymmShift.lean#L91-L93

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_perm_882f552d5e92 (W : Ideal (MRing ι F)) {n : ℕ} (x : Fin n → K → ℤ) (c : ℕ)
    {L L' : List (K → ℤ)} (h : L.Perm L') : H W x c L = H W x c L' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«HsymmShiftProof».«H_perm» := P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_perm_882f552d5e92
