-- Prove2me | Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
-- name    : GroundTheory.LocalField.FormalGroup.IdealPoint.val_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:25:13.780078+00:00
-- url     : https://prove2.me/theorems/ca9794f4-cd1b-5708-96a4-4db55d0d18fe
-- title:
--   Ideal Point: val injective
-- statement:
--   The Ideal Point construction uses the val injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePoints.lean#L348-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePoints.lean#L348-L348

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_38.hex_bc.Def_GroundTheory_LocalFields_ExamplesLaurent
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MvPowerSeries Topology Filter
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] {Ω : Type*} [Field Ω] [ValuativeRel Ω]
variable {F G H : _root_.FormalGroup 𝒪[K]}
open GroundTheory.LocalField.FormalGroup.IdealPoint

theorem GroundTheory.LocalField.FormalGroup.IdealPoint.val_injective : Function.Injective (val : IdealPoint Ω F → Ω) := by sorry
