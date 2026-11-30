-- Prove2me | Theorems.hex_4b.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_tailMono_castAdd_8d78cdd6d587
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_tailMono_castAdd_8d78cdd6d587
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:16:14.529432+00:00
-- url     : https://prove2.me/theorems/4bc89d93-0d98-556f-b025-e19ba1c72070
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number tail Mono cast Add 8d78cdd6d587: P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number tail Mono cast Add 8d78cdd6d587
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number tail Mono cast Add 8d78cdd6d587 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number tail Mono cast Add 8d78cdd6d587 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L110-L117

import Mathlib
import Definitions.hex_87.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitTer
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_tailMono_castAdd_8d78cdd6d587 (N r : ℕ) (i : Fin N) : tailMono N r (Fin.castAdd r i) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPairNumber».«tailMono_castAdd» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_tailMono_castAdd_8d78cdd6d587
