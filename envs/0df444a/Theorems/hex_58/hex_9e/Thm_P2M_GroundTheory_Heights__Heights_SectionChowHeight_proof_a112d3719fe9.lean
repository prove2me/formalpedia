-- Prove2me | Theorems.hex_58.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_SectionChowHeight_proof_a112d3719fe9
-- name    : P2M_GroundTheory_Heights__Heights_SectionChowHeight_proof_a112d3719fe9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:17:27.32731+00:00
-- url     : https://prove2.me/theorems/589ef867-da14-5da9-82fa-75520a4455a5
-- title:
--   P2 M Ground Theory Heights  Heights Section Chow Height proof a112d3719fe9: P2 M Ground Theory Heights  Heights Section Chow Height proof a112d3719fe9
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Chow Height proof a112d3719fe9 construction uses the P2 M Ground Theory Heights  Heights Section Chow Height proof a112d3719fe9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionChowHeight.lean#L66-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionChowHeight.lean#L66-L136

import Mathlib
import Definitions.hex_b1.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionChowHeight
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_30.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ArchOfPlacesEmbedding
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_21.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionChowHeight
import Theorems.hex_be.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExtend_proof_14040d77a0cf
import Theorems.hex_78.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_ComplexChowFormToChowForm_proof_775875bd000c
import Theorems.hex_f5.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_DivCycleGeneric_proof_19c8cc37fe81
import Theorems.hex_43.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_DivSuppHorizontalArithVar_proof_16edd21d2752
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964
import Theorems.hex_6e.hex_77.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_proof_ff7660ddc2d5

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt)
open Classical

theorem P2M_GroundTheory_Heights__Heights_SectionChowHeight_proof_a112d3719fe9 (hSec : ChowFormSection.Statement) : SectionChowHeight.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionChowHeight».«proof» := P2M_GroundTheory_Heights__Heights_SectionChowHeight_proof_a112d3719fe9
