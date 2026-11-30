-- Prove2me | Theorems.hex_cd.hex_be.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Top_isHomogeneous_fibreClass_79caf4ba8a5c
-- name    : P2M_GroundTheory_Heights__Heights_RestTerms_Top_isHomogeneous_fibreClass_79caf4ba8a5c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:21:59.550995+00:00
-- url     : https://prove2.me/theorems/cdbe29ab-bb46-415f-9ae2-f24e7e934dcf
-- title:
--   P2 M Ground Theory Heights  Heights Rest Terms Top is Homogeneous fibre Class 79caf4ba8a5c: P2 M Ground Theory Heights  Heights Rest Terms Top is Homogeneous fibre Class 79caf4ba8a5c
-- statement:
--   The P2 M Ground Theory Heights  Heights Rest Terms Top is Homogeneous fibre Class 79caf4ba8a5c construction uses the P2 M Ground Theory Heights  Heights Rest Terms Top is Homogeneous fibre Class 79caf4ba8a5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/PSameFactorFormula.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/PSameFactorFormula.lean#L54-L62

import Mathlib
import Definitions.hex_e3.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_BlockValue
import Definitions.hex_c7.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsCoinv
import Definitions.hex_5b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsTop
import Definitions.hex_47.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PSameFactorFormula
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

theorem P2M_GroundTheory_Heights__Heights_RestTerms_Top_isHomogeneous_fibreClass_79caf4ba8a5c (hV : VandermondeOfHomogeneous.Statement) (f r a : ℕ)
    (c : SmallBlock) :
    (fibreClass f r a c).IsHomogeneous (f * (r * (r - 1) / 2 + a * (a - 1) / 2)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RestTerms».«Top».«isHomogeneous_fibreClass» := P2M_GroundTheory_Heights__Heights_RestTerms_Top_isHomogeneous_fibreClass_79caf4ba8a5c
