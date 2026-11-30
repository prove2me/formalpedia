-- Prove2me | Theorems.hex_c8.hex_42.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Top_rectangle_mem_partitionsOf_35563b48a979
-- name    : P2M_GroundTheory_Heights__Heights_RestTerms_Top_rectangle_mem_partitionsOf_35563b48a979
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:32:45.615488+00:00
-- url     : https://prove2.me/theorems/c84210e1-4164-46ac-8be0-a969a2dc2fc7
-- title:
--   P2 M Ground Theory Heights  Heights Rest Terms Top rectangle mem partitions Of 35563b48a979: P2 M Ground Theory Heights  Heights Rest Terms Top rectangle mem partitions Of 35563b48a979
-- statement:
--   The P2 M Ground Theory Heights  Heights Rest Terms Top rectangle mem partitions Of 35563b48a979 construction uses the P2 M Ground Theory Heights  Heights Rest Terms Top rectangle mem partitions Of 35563b48a979 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/Expand.lean#L363-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/Expand.lean#L363-L369

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_15.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Expand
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
open GroundTheory.Heights₂.Heights.RestTerms
open GroundTheory.Heights₂.Heights.RestTerms.Top
open MvPolynomial Finset
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_RestTerms_Top_rectangle_mem_partitionsOf_35563b48a979 (r a t : ℕ) :
    rectangle r a ∈ partitionsOf r t ↔ t = r * a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RestTerms».«Top».«rectangle_mem_partitionsOf» := P2M_GroundTheory_Heights__Heights_RestTerms_Top_rectangle_mem_partitionsOf_35563b48a979
